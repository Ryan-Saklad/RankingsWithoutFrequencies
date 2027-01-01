module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapReductionStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapCharge

@[expose] public section

/-! # One choice of within-list comparisons for every possible word -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin WeakJoin.PivotList
open scoped Classical

/-- Select the common comparison set before seeing any rankings. The
block family is computed from a comparison word alone. -/
theorem greedyRankPivotGapReduction (V : Type*) [Fintype V] [LinearOrder V] :
    GreedyRankPivotGapReduction V := by
  intro k b hb size
  obtain ⟨f, _, cost⟩ := exists_lists size
  refine ⟨tests f, cost, fun w i => aligned f w (2^i*b^2), ?_, ?_, ?_⟩
  · exact fun w i => aligned_pairwise f w _
  · exact fun _ _ _ h => aligned_card h
  · exact fun _ _ _ miss => gap_square_le f hb miss

/-- A bound for arbitrary observed words gives a common pivot set for
all rankings sharing a word with a member of the population. Repeated
answers are counted only once. -/
theorem greedyRankPivotGaps_of_words {V : Type*} [Fintype V] [LinearOrder V]
    (words : GreedyRankPivotGapWords V) : GreedyRankPivotGaps V := by
  intro k b _ cap hb size
  obtain ⟨L, cost, choose⟩ := words k b hb size
  refine ⟨L, cost, fun A ha => ?_⟩
  obtain ⟨P, count, gaps⟩ := choose (A.image (code rankComparisonBit L))
    (card_image_le.trans (ha.trans cap))
  refine ⟨P, by omega, ?_⟩
  rintro r ⟨a, h, word⟩
  have hr := gaps r (mem_image.mpr ⟨a, h, word⟩)
  exact hr.trans (Nat.mul_le_mul_right _ (by decide : 32 ≤ 64))

end RankingsWithoutFrequencies.Foundations.Choice
