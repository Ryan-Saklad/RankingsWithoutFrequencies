module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionStatement

@[expose] public section

/-! # Ordered reconstruction using paired paths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- A single ordered fit retains four successes whenever available. It attains
the unrestricted maximum for simultaneous winners when at most four people
succeed or at most two fail at the empirical optimum, in particular for K ≤ 7.
The loss in units of 1/K is bounded by the truncated difference K − 7. -/
def GreedyRankConjunctionPacking (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ min 4 k ≤ j ∧ (k ≤ 4 ∨ K ≤ k + 2 → j = k) ∧ k - j ≤ K - 7

/-- With unrestricted maximum k/K, a single ordered reconstruction reaches
every target t ≤ k with ⌊(t − 1)/2⌋(t − 1) < k. It therefore recovers at
least ⌊√(2k)⌋ successes as well as the four-hit and two-failure guarantees. -/
def GreedyRankConjunctionScale (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V),
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ min 4 k ≤ j ∧ (k ≤ 4 ∨ K ≤ k + 2 → j = k) ∧ k - j ≤ K - 7 ∧
      Nat.sqrt (2 * k) ≤ j ∧
      ∀ t : ℕ, t ≤ k → (2 ≤ t → (t - 1) / 2 * (t - 1) < k) → t ≤ j

end RankingsWithoutFrequencies.Foundations.Choice
