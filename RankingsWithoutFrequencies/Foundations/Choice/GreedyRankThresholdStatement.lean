module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankConjunctionPackingStatement

@[expose] public section

/-! # How many simultaneous winners an ordered decomposition can preserve -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- Let k/K be the unrestricted maximum probability of satisfying a set of
winner requirements. Some ordered fit captures at least min(5,k) successes
and attains the maximum when k ≤ 5 or K − k ≤ 2. In particular every upper
endpoint is attained through K = 8, and at K = 9 the loss is at most 1/9. -/
def GreedyRankThreshold (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ min 5 k ≤ j ∧ (k ≤ 5 ∨ K ≤ k + 2 → j = k) ∧ k - j ≤ K - 8 ∧
      (K ≤ 8 → eventMass g E = eventMass w E) ∧
      (K = 9 → eventMass w E - eventMass g E ≤ 1 / 9) ∧
      Nat.sqrt (2 * k) ≤ j ∧
      ∀ t : ℕ, t ≤ k → (2 ≤ t → (t - 1) / 2 * (t - 1) < k) → t ≤ j

end RankingsWithoutFrequencies.Foundations.Choice
