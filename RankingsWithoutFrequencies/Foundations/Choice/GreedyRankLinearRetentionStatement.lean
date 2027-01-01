module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankThresholdStatement

@[expose] public section

/-! # Constant-factor linear retention guarantee for greedy rank decompositions -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- Whenever an unrestricted empirical fit on a `1/K` menu grid attains `k`
simultaneous winner successes, an ordered (greedy) decomposition retains `j`
successes satisfying `k ≤ 482 * j` (equivalently `⌈k / 482⌉ ≤ j`, i.e., a
universal constant competitive ratio `j ≥ k / 482`). -/
def GreedyRankLinearRetention (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ k ≤ 482 * j

/-- On an exact menu grid, compare the optimal simultaneous-winner count to
that of a single greedy fit by a factor independent of the grid size. -/
def GreedyRankRetentionAt (V : Type*) [Fintype V] [LinearOrder V] (factor : ℕ) : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ k ≤ factor * j

/-- Some greedy fit retains at least one success in every 274 at the unrestricted
optimum for simultaneous winners, rounding the retained count up. -/
def GreedyRankDyadicRetention (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  GreedyRankRetentionAt V 274

/-- Some greedy fit retains at least one success in every 121 at the unrestricted
optimum for simultaneous winners, rounding the retained count up. -/
def GreedyRankEgyptianRetention (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  GreedyRankRetentionAt V 121

/-- Some greedy fit retains at least one success in every 108 at the unrestricted
optimum for simultaneous winners, rounding the retained count up. -/
def GreedyRankWeightedRetention (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  GreedyRankRetentionAt V 108

end RankingsWithoutFrequencies.Foundations.Choice
