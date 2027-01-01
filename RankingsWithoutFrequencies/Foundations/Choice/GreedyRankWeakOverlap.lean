module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeak
import Mathlib.Tactic

@[expose] public section

/-! # Splitting the private words until each cell contains one -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool} {A B : Finset X} {t : ℕ}

/-- No equality of support sizes is needed for the stronger one-sided bounds. -/
theorem weakPatternIncomparable : WeakPatternIncomparable X I := by
  intro w sep t A B h left right ht
  exact ⟨h.two_mul_add_one_le sep ht left right, fun many =>
    (h.three_mul_le sep ht many right).2⟩

private theorem size_exclusive (A B : Finset X) :
    (A ∆ B).card = (A \ B).card + (B \ A).card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1

private theorem combine {m n c d t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (l : 2*(m*(t+1)+1) ≤ 2*c + m*(m+1))
    (r : 2*(n*(t+1)+1) ≤ 2*d + n*(n+1)) :
    2*((m+n)*(t+1+1)+1) ≤ 2*(c+d) + (m+n)*(m+n+1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  nlinarith only [l, r, Nat.zero_le (u*v)]

private theorem singleton_common (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (ne : A ≠ B) (size : (A ∆ B).card = 1) :
    t + 1 ≤ (A ∩ B).card := by
  have a := h.card_gt sep ne
  have b := h.symm.card_gt sep ne.symm
  rw [size_exclusive, card_sdiff, card_sdiff, inter_comm B A] at size
  omega

/-- Let m be the total number of words private to either support and c the number
of common words. Then c ≥ m(t+1)+1−m(m+1)/2. The supports may have unequal sizes. -/
theorem SameWeakPatterns.overlap (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (ne : A ≠ B) :
    2*((A ∆ B).card*(t+1)+1) ≤ 2*(A ∩ B).card + (A ∆ B).card*((A ∆ B).card+1) := by
  induction t generalizing A B with
  | zero =>
    have pos := card_pos.mpr (symmDiff_nonempty.mpr ne)
    by_cases one : (A ∆ B).card = 1
    · have := singleton_common h sep ne one
      rw [one]
      omega
    · have two : 2 ≤ (A ∆ B).card := by omega
      nlinarith [Nat.mul_le_mul_right ((A ∆ B).card+1) two]
  | succ t ih =>
    have pos := card_pos.mpr (symmDiff_nonempty.mpr ne)
    by_cases one : (A ∆ B).card = 1
    · have := singleton_common h sep ne one
      rw [one]
      omega
    obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp
      (show 1 < (A ∆ B).card by omega)
    have distinguish : ∃ i, w x i ≠ w y i := by
      by_contra! agree
      exact diff (sep (funext agree))
    obtain ⟨i, hi⟩ := distinguish
    let part := fun (C : Finset X) (b : Bool) => C.filter (fun z => w z i = b)
    have split (C : Finset X) : (part C true).card + (part C false).card = C.card := by
      simpa [part] using card_filter_add_card_filter_not (s := C) (fun z => w z i = true)
    have common (b : Bool) : part (A ∩ B) b = part A b ∩ part B b :=
      filter_inter_distrib _ _ _
    have exclusive (b : Bool) : part (A ∆ B) b = part A b ∆ part B b := by
      ext z
      simp only [part, mem_filter, mem_symmDiff]
      tauto
    have nonempty (b : Bool) : 0 < (part (A ∆ B) b).card := by
      have binary : ∀ u v : Bool, u ≠ v → ∀ b, u = b ∨ v = b := by decide
      apply card_pos.mpr
      rcases binary _ _ hi b with eq | eq
      · exact ⟨x, mem_filter.mpr ⟨hx, eq⟩⟩
      · exact ⟨y, mem_filter.mpr ⟨hy, eq⟩⟩
    have bound (b : Bool) :
        2*((part (A ∆ B) b).card*(t+1)+1) ≤ 2*(part (A ∩ B) b).card +
          (part (A ∆ B) b).card*((part (A ∆ B) b).card+1) := by
      rw [exclusive, common]
      apply ih (h.cell i b)
      apply symmDiff_nonempty.mp
      rw [← exclusive]
      exact card_pos.mp (nonempty b)
    rw [← split (A ∆ B), ← split (A ∩ B)]
    exact combine (nonempty true) (nonempty false) (bound true) (bound false)

/-- The overlap bound for two supports of the same cardinality. -/
theorem weakPatternOverlap : WeakPatternOverlap X I := by
  intro w sep t r A B eq ne replace h
  have common : (A ∩ B).card + r = A.card := by
    rw [card_sdiff, inter_comm B A] at replace
    have := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
    omega
  have privateCount : (A ∆ B).card = 2*r := by
    rw [size_exclusive, replace, card_sdiff]
    omega
  have bound := h.overlap sep ne
  rw [privateCount] at bound
  nlinarith only [bound, common]

end RankingsWithoutFrequencies.Foundations.Choice
