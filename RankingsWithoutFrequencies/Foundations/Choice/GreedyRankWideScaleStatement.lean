module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostScale

@[expose] public section

/-! # Real and integral query scales for population recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakJoin

/-- For positive numbers of names and population bounds, the integral
query scale and the logarithmic scale differ by at most a factor of three. -/
def GreedyRankWideScale : Prop :=
  ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
    recoveryLogScale n k ≤ 3 * (recoveryScale n k : ℝ) ∧
      (recoveryScale n k : ℝ) ≤ 3 * recoveryLogScale n k

end RankingsWithoutFrequencies.Foundations.Choice
