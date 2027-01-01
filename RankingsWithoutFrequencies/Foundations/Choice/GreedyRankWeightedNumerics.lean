module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Rational bounds for the weighted retention coefficient

At exponent three thirteenths, all root comparisons reduce to integer
inequalities. The geometric sum for the dyadic tail is less than 3/2.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

private theorem weightedPower_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : x ^ 3 ≤ q ^ 13) : x ^ (3 / 13 : ℝ) ≤ q := by
  apply le_of_pow_le_pow_left₀ (by decide : 13 ≠ 0) hq
  rw [← Real.rpow_mul_natCast hx,
    show (3 / 13 : ℝ) * ((13 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact h

/-- An integer certificate for a rational upper bound on a positive-denominator
rational raised to the power 3/13. -/
theorem greedyRankWeightedRpow_le {n d q p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (h : n ^ 3 * p ^ 13 ≤ q ^ 13 * d ^ 3) :
    ((n : ℝ) / d) ^ (3 / 13 : ℝ) ≤ (q : ℝ) / p := by
  apply weightedPower_le (by positivity) (by positivity)
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem weightedTwo_le : (2 : ℝ) ^ (3 / 13 : ℝ) ≤ 117346046001 / 100000000000 :=
  weightedPower_le (by norm_num) (by norm_num) (by norm_num)

/-- The geometric series for the dyadic remainder has ratio strictly below one. -/
theorem greedyRankWeightedRatio : (2 : ℝ) ^ (3 / 13 : ℝ) / 2 < 1 := by
  linarith only [weightedTwo_le]

/-- The weighted sum of the reciprocal scales at exponent 3/13 gives a
strict lower bound of 6391788/100000000 for the fractional gain in the cut estimate. -/
theorem greedyRankCreditMoment :
    8 * (1 / 8 : ℝ) ^ (3 / 13 : ℝ) +
      7 * ((2 : ℝ) ^ (3 / 13 : ℝ) / 2 + (3 : ℝ) ^ (3 / 13 : ℝ) / 3 +
        (7 : ℝ) ^ (3 / 13 : ℝ) / 7 + (43 : ℝ) ^ (3 / 13 : ℝ) / 43 +
        (1807 : ℝ) ^ (3 / 13 : ℝ) / 1807 +
        ((3263442 : ℝ) ^ (3 / 13 : ℝ) / 3263442) *
          (((2 : ℝ) ^ (3 / 13 : ℝ) / 2) / (1 - (2 : ℝ) ^ (3 / 13 : ℝ) / 2))) <
      15 * (1 - 6391788 / 100000000) := by
  have h₈ : (1 / 8 : ℝ) ^ (3 / 13 : ℝ) ≤ 61886314266 / 100000000000 :=
    weightedPower_le (by norm_num) (by norm_num) (by norm_num)
  have h₃ : (3 : ℝ) ^ (3 / 13 : ℝ) ≤ 128856076924 / 100000000000 :=
    weightedPower_le (by norm_num) (by norm_num) (by norm_num)
  have h₇ : (7 : ℝ) ^ (3 / 13 : ℝ) ≤ 156683269231 / 100000000000 :=
    weightedPower_le (by norm_num) (by norm_num) (by norm_num)
  have h₄₃ : (43 : ℝ) ^ (3 / 13 : ℝ) ≤ 238206857052 / 100000000000 :=
    weightedPower_le (by norm_num) (by norm_num) (by norm_num)
  have ha : (1807 : ℝ) ^ (3 / 13 : ℝ) ≤ 564424331805 / 100000000000 :=
    weightedPower_le (by norm_num) (by norm_num) (by norm_num)
  have hb : (3263442 : ℝ) ^ (3 / 13 : ℝ) ≤ 3185341329619 / 100000000000 :=
    weightedPower_le (by norm_num) (by norm_num) (by norm_num)
  have hsum : ((2 : ℝ) ^ (3 / 13 : ℝ) / 2) / (1 - (2 : ℝ) ^ (3 / 13 : ℝ) / 2) ≤ 71 / 50 := by
    rw [div_le_iff₀ (sub_pos.mpr greedyRankWeightedRatio)]
    linarith only [weightedTwo_le]
  have htail := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (3263442 : ℝ) ^ (3 / 13 : ℝ) / 3263442 by positivity)
  linarith only [h₈, weightedTwo_le, h₃, h₇, h₄₃, ha, hb, htail]

/-- The weighted sum of the reciprocal scales at exponent 3/13 gives a
strict lower bound of 6391747/100000000 for the fractional gain in the cut estimate. -/
theorem greedyRankWeightedMoment :
    8 * (1 / 8 : ℝ) ^ (3 / 13 : ℝ) +
      7 * ((2 : ℝ) ^ (3 / 13 : ℝ) / 2 + (3 : ℝ) ^ (3 / 13 : ℝ) / 3 +
        (7 : ℝ) ^ (3 / 13 : ℝ) / 7 + (43 : ℝ) ^ (3 / 13 : ℝ) / 43 +
        (1807 : ℝ) ^ (3 / 13 : ℝ) / 1807 +
        ((3263442 : ℝ) ^ (3 / 13 : ℝ) / 3263442) *
          (((2 : ℝ) ^ (3 / 13 : ℝ) / 2) / (1 - (2 : ℝ) ^ (3 / 13 : ℝ) / 2))) <
      15 * (1 - 6391747 / 100000000) :=
  greedyRankCreditMoment.trans (by norm_num)

/-- The weighted sum of the reciprocal scales at exponent 3/13 gives a
strict lower bound of 63917/1000000 for the fractional gain in the cut estimate. -/
theorem greedyRankWeightedCoefficient :
    8 * (1 / 8 : ℝ) ^ (3 / 13 : ℝ) +
      7 * ((2 : ℝ) ^ (3 / 13 : ℝ) / 2 + (3 : ℝ) ^ (3 / 13 : ℝ) / 3 +
        (7 : ℝ) ^ (3 / 13 : ℝ) / 7 + (43 : ℝ) ^ (3 / 13 : ℝ) / 43 +
        (1807 : ℝ) ^ (3 / 13 : ℝ) / 1807 +
        ((3263442 : ℝ) ^ (3 / 13 : ℝ) / 3263442) *
          (((2 : ℝ) ^ (3 / 13 : ℝ) / 2) / (1 - (2 : ℝ) ^ (3 / 13 : ℝ) / 2))) <
      15 * (1 - 63917 / 1000000) :=
  greedyRankWeightedMoment.trans (by norm_num)

end RankingsWithoutFrequencies.Foundations.Choice
