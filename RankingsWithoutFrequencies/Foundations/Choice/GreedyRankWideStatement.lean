module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostScale

@[expose] public section

/-! # Logarithmic scale for weak ranking queries at arbitrary widths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- The query scale for n names, support size or cap k and width t.
Both logarithms use base two. -/
noncomputable def WeakJoin.wideLogScale (n k t : ℕ) : ℝ :=
  1 + Real.logb 2 (1 + (n : ℝ)/k) / Real.logb 2 (1 + (t : ℝ)/(k*n))

end RankingsWithoutFrequencies.Foundations.Choice
