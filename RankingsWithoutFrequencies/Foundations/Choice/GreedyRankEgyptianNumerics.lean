module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Numerical bound for the reciprocal-scale deficit argument

All fifth-root bounds are rational upper estimates certified by fifth powers.
The dyadic tail only needs a bound of two on its geometric sum.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

private theorem egyptianFifthRoot_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : x ≤ q ^ 5) : x ^ (1 / 5 : ℝ) ≤ q := by
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hq
  rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hx (by decide : 5 ≠ 0)]
  exact h

private theorem egyptianTwo_le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 114870 / 100000 :=
  egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)

/-- The geometric series for the dyadic remainder has ratio strictly below one. -/
theorem greedyRankEgyptianRatio : (2 : ℝ) ^ (1 / 5 : ℝ) / 2 < 1 := by
  linarith only [egyptianTwo_le]

/-- The weighted sum of the reciprocal scales at exponent one fifth is
strictly below the coefficient required for retention of one unit in 121. -/
theorem greedyRankEgyptianCoefficient :
    6 * (1 / 6 : ℝ) ^ (1 / 5 : ℝ) +
      5 * ((2 : ℝ) ^ (1 / 5 : ℝ) / 2 + (3 : ℝ) ^ (1 / 5 : ℝ) / 3 +
        (7 : ℝ) ^ (1 / 5 : ℝ) / 7 + (43 : ℝ) ^ (1 / 5 : ℝ) / 43 +
        (1807 : ℝ) ^ (1 / 5 : ℝ) / 1807 +
        ((3263442 : ℝ) ^ (1 / 5 : ℝ) / 3263442) *
          (((2 : ℝ) ^ (1 / 5 : ℝ) / 2) / (1 - (2 : ℝ) ^ (1 / 5 : ℝ) / 2))) <
      11 * (1 - 6 / 121) := by
  have h₆ : (1 / 6 : ℝ) ^ (1 / 5 : ℝ) ≤ 69883 / 100000 :=
    egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)
  have h₃ : (3 : ℝ) ^ (1 / 5 : ℝ) ≤ 124574 / 100000 :=
    egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)
  have h₇ : (7 : ℝ) ^ (1 / 5 : ℝ) ≤ 147578 / 100000 :=
    egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)
  have h₄₃ : (43 : ℝ) ^ (1 / 5 : ℝ) ≤ 212175 / 100000 :=
    egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)
  have ha : (1807 : ℝ) ^ (1 / 5 : ℝ) ≤ 448118 / 100000 :=
    egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)
  have hb : (3263442 : ℝ) ^ (1 / 5 : ℝ) ≤ 2007869 / 100000 :=
    egyptianFifthRoot_le (by norm_num) (by norm_num) (by norm_num)
  have hsum : ((2 : ℝ) ^ (1 / 5 : ℝ) / 2) / (1 - (2 : ℝ) ^ (1 / 5 : ℝ) / 2) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr greedyRankEgyptianRatio)]
    linarith only [egyptianTwo_le]
  have htail := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (3263442 : ℝ) ^ (1 / 5 : ℝ) / 3263442 by positivity)
  linarith only [h₆, egyptianTwo_le, h₃, h₇, h₄₃, ha, hb, htail]

end RankingsWithoutFrequencies.Foundations.Choice
