module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRecoveryStatement
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Logarithmic scale of exact weak comparison recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- The real-valued query scale for n names and positive support size
or size bound k. The logarithm is in base two. -/
noncomputable def WeakJoin.recoveryLogScale (n k : ℕ) : ℝ :=
  1 + (n : ℝ) * Real.logb 2 (1 + (n : ℝ)/k)

/-- An explicit linear upper bound for the base-two logarithm. -/
theorem WeakJoin.logb_two_add_one_le {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1+x) ≤ 29/20*x := by
  unfold Real.logb
  apply (div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr
  have low : 20/29 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have log := Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)
  nlinarith only [log, mul_le_mul_of_nonneg_left low hx]

end RankingsWithoutFrequencies.Foundations.Choice
