module

public import RankingsWithoutFrequencies.Foundations.Combinatorics.CubeNeighborhoodStatement
public import Mathlib.Tactic.Linarith

/-! # Splitting a cube neighborhood across one coordinate -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Combinatorics

open Finset
open scoped symmDiff

namespace cubeNeighborhood

variable {I : Type*} [DecidableEq I] {s : Finset I} {M U : Finset (Finset I)}
    {x : Finset I}

theorem mem : x ∈ cubeNeighborhood s M ↔
    x ∈ M ∨ ∃ y ∈ M, ∃ i ∈ s, y ∆ {i} = x := by simp [cubeNeighborhood, and_assoc, ← exists_and_left]

theorem subset (s : Finset I) (M : Finset (Finset I)) : M ⊆ cubeNeighborhood s M :=
  subset_union_left

theorem mono (s : Finset I) (h : U ⊆ M) : cubeNeighborhood s U ⊆ cubeNeighborhood s M :=
  union_subset_union h (image_subset_image (product_subset_product h Subset.rfl))

private def side (i : I) (b : Bool) (M : Finset (Finset I)) : Finset (Finset I) :=
  M.filter fun y => decide (i ∈ y) = b

private theorem total (i : I) (b : Bool) (M : Finset (Finset I)) :
    (side i b M).card + (side i (!b) M).card = M.card := by
  cases b
  · rw [add_comm]
    simpa [side] using card_filter_add_card_filter_not (s := M) (fun y => i ∈ y)
  · simpa [side] using card_filter_add_card_filter_not (s := M) (fun y => i ∈ y)

private theorem stays (i : I) (b : Bool) :
    cubeNeighborhood (s.erase i) (side i b M) ⊆ side i b (cubeNeighborhood s M) := by
  intro x hx
  rcases mem.mp hx with h | ⟨y, hy, j, hj, rfl⟩
  · exact mem_filter.mpr ⟨subset s M (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  · obtain ⟨h₁, h₂⟩ := mem_filter.mp hy
    obtain ⟨hne, hjs⟩ := mem_erase.mp hj
    refine mem_filter.mpr ⟨mem.mpr (.inr ⟨y, h₁, j, hjs, rfl⟩), ?_⟩
    simpa [mem_symmDiff, hne.symm] using h₂

private theorem crosses (i : I) (hi : i ∈ s) (b : Bool) :
    (side i b M).card ≤ (side i (!b) (cubeNeighborhood s M)).card := by
  let f := fun x : Finset I => x ∆ {i}
  have inj : Function.Injective f := by
    have h : Function.Involutive f := fun _ => symmDiff_symmDiff_cancel_right _ _
    exact h.injective
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem.mpr (.inr ⟨y, h₁, i, hi, rfl⟩), ?_⟩
  simp [f, mem_symmDiff, ← h₂]

/-- Split the family along one available coordinate, naming the larger
part first. The neighborhood on the smaller side also contains the flips
of all points on the larger side. -/
theorem split (hs : s.Nonempty) (M : Finset (Finset I)) :
    ∃ (u : Finset I) (A B : Finset (Finset I)), u ⊂ s ∧ u.card + 1 = s.card ∧
      A.card + B.card = M.card ∧ B.card ≤ A.card ∧
      (cubeNeighborhood u A).card +
        max (cubeNeighborhood u B).card A.card ≤ (cubeNeighborhood s M).card := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨b, hb⟩ : ∃ b : Bool, (side i (!b) M).card ≤ (side i b M).card := by
    rcases le_total (side i true M).card (side i false M).card with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨s.erase i, side i b M, side i (!b) M, erase_ssubset hi, card_erase_add_one hi, total i b M, hb, ?_⟩
  exact (Nat.add_le_add (card_le_card (stays i b))
    (max_le (card_le_card (stays i (!b))) (crosses i hi b))).trans_eq (total i b _)

/-- The exact small-set lower bound for the closed neighborhood, valid
also beyond the range where the quadratic is increasing. -/
theorem quadratic (s : Finset I) (M : Finset (Finset I)) (hm : 0 < M.card) :
    2 + (2*s.card+1)*M.card ≤ 2*(cubeNeighborhood s M).card + M.card*M.card := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · have := card_le_card (subset (∅ : Finset I) M)
      rw [card_empty]
      nlinarith
    obtain ⟨u, A, B, hsub, hu, hc, hab, he⟩ := split h M
    have ihA := ih u hsub A (by omega)
    by_cases hb : 0 < B.card
    · have ihB := ih u hsub B hb
      have H := (Nat.add_le_add_left (le_max_left _ _) _).trans he
      rw [← hc, ← hu]
      have hp : A.card + B.card ≤ A.card*B.card + 1 := by
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (show A.card ≠ 0 by omega)
        obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
        rw [ha, hb']
        nlinarith
      nlinarith only [ihA, ihB, H, hp]
    · have H := (Nat.add_le_add_left (le_max_right _ _) _).trans he
      rw [show M.card = A.card by omega, ← hu]
      nlinarith only [ihA, H]

/-- When the family has at least two more members than the dimension,
the closed neighborhood has size at least `(n²+3n−2)/2`. -/
theorem extra (s : Finset I) (M : Finset (Finset I)) (hm : s.card+2 ≤ M.card) :
    s.card*s.card+3*s.card ≤ 2*(cubeNeighborhood s M).card + 2 := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    obtain ⟨U, huM, huCard⟩ := exists_subset_card_eq hm
    suffices s.card*s.card+3*s.card ≤ 2*(cubeNeighborhood s U).card + 2 by
      have := card_le_card (mono s huM)
      omega
    obtain ⟨u, A, B, hsub, hu, hc, hab, he⟩ := split h U
    rw [huCard, ← hu] at hc
    rw [← hu]
    by_cases ha : u.card+2 ≤ A.card
    · have ihA := ih u hsub A ha
      have H := (Nat.add_le_add_left (le_max_right _ _) _).trans he
      nlinarith only [ihA, H, ha]
    have ihA := quadratic u A (by omega)
    have ihB := quadratic u B (by omega)
    have H := (Nat.add_le_add_left (le_max_left _ _) _).trans he
    have hp : 2*(A.card+B.card) ≤ A.card*B.card + 4 := by
      obtain ⟨a, ha'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ A.card by omega)
      obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ B.card by omega)
      rw [ha', hb']
      nlinarith
    have h1 := congrArg (fun k => k*k) hc
    have h2 := congrArg (fun k => u.card*k) hc
    nlinarith only [ihA, ihB, H, hp, h1, h2, hc]

end cubeNeighborhood

end RankingsWithoutFrequencies.Foundations.Combinatorics
