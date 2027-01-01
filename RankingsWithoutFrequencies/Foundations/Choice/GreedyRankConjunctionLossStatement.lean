module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionStatement

@[expose] public section

/-! # Loss of an ordered fit on simultaneous winner requirements -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- On a grid of size K the unrestricted maximum for a conjunction of winners is
k/K. Some single ordered fit retains at least two successes whenever k ≥ 2.
It attains the optimum if k ≤ 2 or K − k ≤ 2, in particular for K ≤ 5.
The loss in units of 1/K is at most the natural-number difference K − 5. -/
def GreedyRankConjunctionLoss (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ min 2 k ≤ j ∧ (k ≤ 2 ∨ K ≤ k + 2 → j = k) ∧ k - j ≤ K - 5

end RankingsWithoutFrequencies.Foundations.Choice
