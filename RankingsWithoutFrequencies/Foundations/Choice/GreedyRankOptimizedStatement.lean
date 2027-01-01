module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankLinearRetentionStatement

@[expose] public section

/-! # Real approximation factors for greedy rank reconstructions -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- On an exact menu grid, compare the optimal simultaneous-winner count to
that of a single greedy fit by a real factor independent of the grid size. -/
def GreedyRankRetentionRatio (V : Type*) [Fintype V] [LinearOrder V] (factor : ℝ) : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ (k : ℝ) ≤ factor * (j : ℝ)

/-- Every simultaneous-winner optimum on an exact menu grid has a greedy fit
with at least ten successes per 1079 optimal successes, rounding up. -/
def GreedyRankOptimizedRetention (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  GreedyRankRetentionRatio V (1079 / 10)

end RankingsWithoutFrequencies.Foundations.Choice
