module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapReduction
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotSelection

@[expose] public section

/-! # A common pivot set for every realization of the observed words -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin WeakJoin.PivotList
open scoped Classical

/-- For any fixed assignment of names to lists, compute blocks directly
from the observed words. Fixing the pivot bits in any order covering the
names bounds every consistent ranking's squared large gaps. -/
theorem WeakJoin.PivotList.choose_gap_bound {V : Type*} [Fintype V] [LinearOrder V]
    {b k : ℕ} (f : V → Fin b) (hb : 40 ≤ b) (size : Fintype.card V ≤ b*k)
    (W : Finset (↥(tests f) → Bool)) (small : W.card ≤ Fintype.card V)
    (order : List V) (cover : ∀ x, x ∈ order) :
    let B := fun w i => aligned f w (2^i*b^2)
    let P := PivotSelection.choose W B b order
    2 * P.card ≤ 3 * k ∧
      ∀ r : Equiv.Perm V, code rankComparisonBit (tests f) r ∈ W →
        (∑ G ∈ pivotGaps r P with 2*b^3 ≤ G.card, G.card^2) ≤ 32 * Fintype.card V := by
  let B := fun w i => aligned f w (2^i*b^2)
  have h := PivotSelection.choose_spec W B hb size small
    (fun w _ _ => aligned_pairwise f w _) (fun _ _ _ _ ha => aligned_card ha) order cover
  exact ⟨h.1, fun _ hw => gap_square_le f (by omega) (h.2 _ hw)⟩

/-- One fixed round of within-list comparisons determines sufficiently
many blocks for a common choice of pivots across at most n words. -/
theorem greedyRankPivotGapWords (V : Type*) [Fintype V] [LinearOrder V] :
    GreedyRankPivotGapWords V := by
  intro k b hb size
  obtain ⟨f, _, cost⟩ := exists_lists size
  refine ⟨tests f, cost, fun W hw => ?_⟩
  let order := (univ : Finset V).toList
  exact ⟨_, choose_gap_bound f hb size W hw order (fun x => by simp [order])⟩

/-- The pivot and squared-gap budgets for a population represented by
at most k rankings hold simultaneously for all compatible rankings. -/
theorem greedyRankPivotGaps (V : Type*) [Fintype V] [LinearOrder V] :
    GreedyRankPivotGaps V :=
  greedyRankPivotGaps_of_words (greedyRankPivotGapWords V)

end RankingsWithoutFrequencies.Foundations.Choice
