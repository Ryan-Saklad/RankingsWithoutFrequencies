module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersStatement
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTreeLemmas
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Reading all rank comparisons from the ordered names -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset RankingsWithoutFrequencies.Foundations.Sequence

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The relative order of two names in the output. Equal names may use
the same position. Names missing from the output give a false bit. -/
def sortedComparison (x : Fin n → V) (p : V × V) : Bool :=
  decide (∃ i j, i ≤ j ∧ x i = p.1 ∧ x j = p.2)

/-- Monotonicity and coverage suffice for decoding. No assumption on
the multiplicities of equal names is needed. -/
theorem sortedComparison_eq (r : Equiv.Perm V) (x : Fin n → V)
    (hs : Monotone (r ∘ x)) (p : V × V)
    (ha : p.1 ∈ Set.range x) (hb : p.2 ∈ Set.range x) :
    sortedComparison x p = rankComparisonBit r p := by
  rw [sortedComparison, rankComparisonBit, decide_eq_decide]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    rw [← hi, ← hj]
    exact hs hij
  · intro h
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    rcases le_total i j with hij | hji
    · exact ⟨i, j, hij, hi, hj⟩
    have h' : r p.2 ≤ r p.1 := by rw [← hi, ← hj]; exact hs hji
    exact ⟨i, i, le_rfl, hi, hi.trans (r.injective (le_antisymm h h'))⟩

omit [LinearOrder V] in
/-- Enumerate a given finite set using exactly its cardinality in wires. -/
theorem exists_sort_input (U : Finset V) :
    ∃ x : Fin U.card → V, Set.range x = (U : Set V) := by
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).val, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (e i).property
  · intro a ha
    exact ⟨e.symm ⟨a, ha⟩, by simp⟩

/-- Postprocessing a sorted vector uses exactly the queries of the
sorting tree and produces every ordered pair bit on the covered set. -/
theorem sortedComparison_tree (U : Finset V) (r : Equiv.Perm V)
    (T : QueryTree (Finset (V × V)) (V × V → Bool) (Fin n → V))
    (hs : Monotone (r ∘ T.run (parallelBits (rankComparisonBit r))))
    (hu : (U : Set V) ⊆ Set.range (T.run (parallelBits (rankComparisonBit r)))) :
    let o := parallelBits (rankComparisonBit r)
    (T.map sortedComparison).depth o = T.depth o ∧
    (T.map sortedComparison).queries o = T.queries o ∧
    ∀ p ∈ U ×ˢ U, (T.map sortedComparison).run o p = rankComparisonBit r p := by
  intro o
  refine ⟨QueryTree.depth_map _ _ _, QueryTree.queries_map _ _ _, ?_⟩
  intro p hp
  rw [QueryTree.run_map]
  exact sortedComparison_eq r _ hs p (hu (mem_product.mp hp).1) (hu (mem_product.mp hp).2)

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
