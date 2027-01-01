module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimax
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefix
import Mathlib.Tactic

@[expose] public section

/-! # Spending one query per unresolved object at the end of the list -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset WeakBatch
open scoped Classical

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool}
  {t k d c u r n : ℕ} {C U : Finset X} {W : Set (Finset X)}

/-- If a completion could miss more than the quadratic radius, the
marked-word threshold applies to the entire undecided set. -/
theorem most_isolation_bound (few : u ≤ t) (twice : 2*r ≤ u) (fits : c+r ≤ k)
    (large : weakPatternRadius t k < r) :
    c+u+u.choose 2 ≤ u*(t+1) := by
  have fail : k + 2*r*r ≤ 2*r*(t+1) := by
    by_contra! h
    exact large.not_ge (WeakPatternLossCandidate.le_radius ⟨by omega, h⟩)
  have hr : 2*r-1+1 = 2*r := by omega
  have base : c+2*r+(2*r).choose 2 ≤ 2*r*(t+1) := by
    rw [Nat.choose_two_right, Nat.mul_assoc 2 r (2*r-1),
      Nat.mul_div_cancel_left _ (by decide)]
    nlinarith only [fits,fail,congrArg (fun n => r*n) hr]
  induction u, twice using Nat.le_induction with
  | base => exact base
  | succ u _ ih =>
    have prev := ih (by omega)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_mul]
    change c+(u+1)+(u+u.choose 2) ≤ u*(t+1)+(t+1)
    omega

private theorem most_step (sep : Function.Injective w)
    (target : weakPatternRadius t k ≤ d ∨ ∀ x, ∃ S : Finset I, S.card ≤ t ∧
      ∀ y, (∀ i ∈ S, w y i = w x i) → y = x)
    (few : U.card ≤ t) (lo : C.card ≤ k)
    (want : d < min (k-C.card) (C.card+U.card-k)) :
    ∃ x ∈ U, ∃ S : Finset I, S.card ≤ t ∧
      ∀ y ∈ C ∪ U, (∀ i ∈ S, w y i = w x i) → y = x := by
  have ne : U.Nonempty := card_pos.mp (by omega)
  rcases target with bound | all
  · have fit := most_isolation_bound (c := C.card) few (by omega) (by omega)
      (bound.trans_lt want)
    have H := weakPatternIsolation ((C ∪ U).image w) (U.image w) t
      (image_mono _ subset_union_right) (ne.image w)
    rw [card_image_of_injective U sep] at H
    obtain ⟨v, hv, S, le, good⟩ :=
      H ((Nat.add_le_add_right (card_image_le.trans (card_union_le C U)) _).trans fit)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,hx,S,le,fun y hy eq => sep (good (w y) (mem_image_of_mem w hy) eq)⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨S,le,eq⟩ := all x
  exact ⟨x,hx,S,le,fun y _ => eq y⟩

/-- Starting with disjoint certain and unresolved lists, an estimate of
size k achieves the desired loss within one query per unresolved member.
Individual membership certificates allow even loss zero. -/
theorem most_prune (sep : Function.Injective w)
    (target : weakPatternRadius t k ≤ d ∨ ∀ x, ∃ S : Finset I, S.card ≤ t ∧
      ∀ y, (∀ i ∈ S, w y i = w x i) → y = x)
    (dis : Disjoint C U) (few : U.card ≤ t) (budget : U.card ≤ n)
    (cover : ∀ A ∈ W, A.card = k ∧ C ⊆ A ∧ A ⊆ C ∪ U) :
    Solves w W (fun A (E : Finset X) => E.card = k ∧ (A \ E).card ≤ d) t n := by
  induction n generalizing W C U with
  | zero =>
    have emp : U = ∅ := card_eq_zero.mp (by omega)
    refine Solves.constant C ?_
    intro A ha
    obtain ⟨len,lo,hi⟩ := cover A ha
    rw [emp,union_empty] at hi
    rw [Subset.antisymm lo hi]
    simp [len]
  | succ n ih =>
    by_cases non : W.Nonempty
    · obtain ⟨A,ha⟩ := non
      obtain ⟨len, lower, upper⟩ := cover A ha
      have lo : C.card ≤ k := (card_le_card lower).trans_eq len
      by_cases done : min (k-C.card) (C.card+U.card-k) ≤ d
      · obtain ⟨E,inc,sub,size⟩ := exists_subsuperset_card_eq
          (subset_union_left (s₁ := C) (s₂ := U)) lo (len.symm.trans_le (card_le_card upper))
        refine Solves.constant E ?_
        intro B hb
        obtain ⟨sz, lB, hB⟩ := cover B hb
        have onLeft : (B \ E).card ≤ (B \ C).card :=
          card_le_card (sdiff_subset_sdiff_right _ inc)
        have onRight : (B \ E).card ≤ ((C ∪ U) \ E).card :=
          card_le_card (sdiff_subset_sdiff_left _ hB)
        rw [card_sdiff_of_subset lB, sz] at onLeft
        rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, size] at onRight
        exact ⟨size, (le_min onLeft onRight).trans done⟩
      obtain ⟨x,hx,S,le,iso⟩ := most_step sep target few lo (lt_of_not_ge done)
      apply Solves.round {S} (by simpa) (k := n) (by simp [Nat.add_comm])
      intro B hb
      let C' := if x ∈ B then insert x C else C
      have dis' : Disjoint C' (U.erase x) := by
        refine disjoint_left.mpr fun y hy hu => ?_
        have hx' := mem_erase.mp hu
        have no : y ∈ C → y ∉ U := fun hy => disjoint_left.mp dis hy
        simp only [C'] at hy
        split at hy
        · exact no ((mem_insert.mp hy).resolve_left hx'.1) hx'.2
        · exact no hy hx'.2
      refine ih dis' (le_trans (card_le_card (erase_subset _ _)) few)
        (by rw [card_erase_of_mem hx]; omega) ?_
      rintro D ⟨hd,agree⟩
      have ans := agree S (mem_singleton_self S)
      obtain ⟨nd,lD,hD⟩ := cover D hd
      have iff : x ∈ B ↔ x ∈ D := by
        constructor
        · intro hit
          obtain ⟨y,hy,eq⟩ := match_word ans hit
          exact (iso y (hD hy) eq) ▸ hy
        · intro hit
          obtain ⟨y,hy,eq⟩ := match_word ans.symm hit
          exact (iso y ((cover B hb).2.2 hy) eq) ▸ hy
      refine ⟨nd,?_,?_⟩
      · unfold C'
        split
        · exact insert_subset (iff.mp (by assumption)) lD
        · exact lD
      intro y hy
      by_cases yx : y = x
      · subst y
        exact mem_union_left _ (by simp [C',iff.mpr hy])
      rcases mem_union.mp (hD hy) with old | opt
      · exact mem_union_left _ (by unfold C'; split <;> simp [old])
      exact mem_union_right _ (mem_erase.mpr ⟨yx, opt⟩)
    · exact Solves.constant ∅ fun A h => (non ⟨A,h⟩).elim

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
