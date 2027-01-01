module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Hidden unit words on t+1 coordinates

The common words are zero and all pairs incident to at least one selected
coordinate. Each selected unit word has a representative among them on
every set of at most t coordinates. With all coordinates selected one
may move zero to the opposite side to gain one further private word.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

variable {I : Type*} [DecidableEq I]

/-- A binary word stored as the finite set of coordinates with answer one. -/
def weakSetBit (x : Finset I) (i : I) : Bool := decide (i ∈ x)

theorem weakSetBit_injective : Function.Injective (weakSetBit (I := I)) := by
  intro x y h
  ext i
  simpa [weakSetBit] using congrFun h i

variable [Fintype I]

private theorem unit_match {t : ℕ} (n : Fintype.card I = t+1) (M : Finset I)
    (Z : Finset (Finset I)) (zero : ∅ ∈ Z)
    (pairs : ∀ i ∈ M, ∀ j, i ≠ j → ({i,j} : Finset I) ∈ Z) :
    SameWeakPatterns weakSetBit t (Z ∪ M.image (fun i => ({i} : Finset I))) Z := by
  intro S hs f
  constructor
  · rintro ⟨x, hx, hit⟩
    rcases mem_union.mp hx with hz | hu
    · exact ⟨x, hz, hit⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    by_cases old : i ∈ S
    · obtain ⟨j, _, miss⟩ := exists_mem_notMem_of_card_lt_card
        (show S.card < (univ : Finset I).card by rw [card_univ, n]; omega)
      refine ⟨{i,j}, pairs i hi j (fun e => miss (e ▸ old)), fun a ha => ?_⟩
      have ne : a ≠ j := fun e => miss (e ▸ ha)
      rw [← hit a ha]
      simp [weakSetBit, ne]
    · refine ⟨∅, zero, fun a ha => ?_⟩
      have ne : a ≠ i := fun e => old (e ▸ ha)
      rw [← hit a ha]
      simp [weakSetBit, ne]
  · rintro ⟨x,hx,hit⟩
    exact ⟨x, mem_union_left _ hx, hit⟩

private theorem pairs_identity (n : ℕ) : 2*n.choose 2+n = n*n := by
  rw [Nat.two_mul_choose_two]
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.succ_sub_one]
    nlinarith

/-- Any m unit words can be hidden by exactly the quadratic number of
common words. The same common family covers every subset of the m words. -/
theorem weakHiddenUnits (t m : ℕ) (n : Fintype.card I = t+1) (few : m ≤ t+1) :
    ∃ Z U : Finset (Finset I), U.card = m ∧ Disjoint Z U ∧
      2 * Z.card + m*(m+1) = 2*(m*(t+1)+1) ∧ SameWeakPatterns weakSetBit t (Z ∪ U) Z := by
  obtain ⟨M, _, size⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset I).card by rw [card_univ, n]; exact few)
  let P := (univ : Finset I).powersetCard 2 \ (univ \ M).powersetCard 2
  let U := M.image fun i => ({i} : Finset I)
  have out : (∅ : Finset I) ∉ P := by simp [P]
  refine ⟨insert ∅ P, U, ?_, ?_, ?_, unit_match n M _ (mem_insert_self _ _) ?_⟩
  · unfold U
    rw [card_image_of_injective _ Finset.singleton_injective, size]
  · refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    simp [P] at hx
  · have a := card_sdiff_add_card_eq_card
      (powersetCard_mono (n := 2) (show univ \ M ⊆ (univ : Finset I) from sdiff_subset))
    change P.card + _ = _ at a
    rw [card_powersetCard, card_powersetCard, card_sdiff_of_subset (subset_univ M),
      card_univ, n, size] at a
    rw [card_insert_of_notMem out]
    have add : t+1-m+m = t+1 := Nat.sub_add_cancel few
    generalize t+1-m = d at a add
    rw [← add] at a ⊢
    nlinarith only [a, pairs_identity d, pairs_identity (d+m)]
  · intro i hi j ne
    refine mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair ne⟩, ?_⟩)
    intro bad
    exact (mem_sdiff.mp ((mem_powersetCard.mp bad).1 (mem_insert_self _ _))).2 hi

/-- On all t+1 coordinates the pairs alone suffice as common words
when the private units oppose the private zero word. -/
theorem weakHiddenEndpoint (t : ℕ) (n : Fintype.card I = t+1) :
    ∃ Z U : Finset (Finset I), U.card = t+1 ∧ Disjoint Z U ∧
      ∅ ∉ Z ∧ ∅ ∉ U ∧ Z.card = (t+1).choose 2 ∧
      SameWeakPatterns weakSetBit t (Z ∪ U) (insert ∅ Z) := by
  let Z := (univ : Finset I).powersetCard 2
  let U := (univ : Finset I).image fun i => ({i} : Finset I)
  have base := unit_match n univ (insert ∅ Z) (mem_insert_self _ _)
    (fun i _ j ne => mem_insert_of_mem (mem_powersetCard.mpr ⟨subset_univ _, card_pair ne⟩))
  refine ⟨Z, U, ?_, ?_, by simp [Z], ?_, by simp [Z,n], ?_⟩
  · unfold U
    rw [card_image_of_injective _ Finset.singleton_injective, card_univ, n]
  · refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    simp [Z] at hx
  · intro hx
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    simp at hi
  · intro S hs f
    constructor
    · rintro ⟨x, hx, hit⟩
      apply (base S hs f).mp
      exact ⟨x, (union_subset_union (subset_insert _ _) Subset.rfl) hx, hit⟩
    · rintro ⟨x, hx, hit⟩
      rcases mem_insert.mp hx with rfl | hz
      · obtain ⟨i, hi, miss⟩ := exists_mem_notMem_of_card_lt_card
          (show S.card < (univ : Finset I).card by rw [card_univ, n]; omega)
        refine ⟨{i}, mem_union_right _ (mem_image_of_mem _ hi), fun a ha => ?_⟩
        have ne : a ≠ i := fun e => miss (e ▸ ha)
        rw [← hit a ha]
        simp [weakSetBit, ne]
      · exact ⟨x, mem_union_left _ hz, hit⟩

end RankingsWithoutFrequencies.Foundations.Choice
