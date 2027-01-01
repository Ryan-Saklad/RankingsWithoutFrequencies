module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Estimates for the ratio of the two query logarithms -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

/-- Keeping the natural logarithm in the additive term gives an
upper bound on the ratio that is uniform in the denominator. -/
theorem logb_ratio_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.logb 2 (1+x) / Real.logb 2 (1+y) ≤ Real.log (1+x) / 2 + x/y := by
  unfold Real.logb
  rw [div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  calc
    _ ≤ Real.log (1+x) / (2*y/(y+2)) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity)
        (Real.le_log_one_add_of_nonneg hy.le)
    _ = Real.log (1+x)/2 + Real.log (1+x)/y := by field_simp
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right
      (Real.log_one_add_le_self (by linarith)) hy.le) _

variable {n k t q : ℕ}

/-- The additive logarithm and the number of pair slots bound Ψ from above. -/
theorem wideLogScale_log_le (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) :
    wideLogScale n k t ≤ 1 + Real.log (1+(n : ℝ)/k)/2 + (n : ℝ)*n/t := by
  have ratio := logb_ratio_le (by positivity : 0 ≤ (n : ℝ)/k)
    (by positivity : 0 < (t : ℝ)/(k*n))
  have eq : (n : ℝ)/k / ((t : ℝ)/(k*n)) = (n : ℝ)*n/t := by field_simp
  rw [eq] at ratio
  unfold wideLogScale
  linarith

/-- A rational upper bound on Ψ for positive n, k and t. -/
theorem wideLogScale_le (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) :
    wideLogScale n k t ≤ 1 + (n : ℝ)/k/2 + (n : ℝ)*n/t := by
  have pos : 0 ≤ (n : ℝ)/k := by positivity
  have log := Real.log_one_add_le_self (by linarith : -1 < (n : ℝ)/k)
  linarith only [wideLogScale_log_le hn hk ht, log]

/-- This estimate covers both n below 32 and the dense regime n < 8k. -/
theorem wideLogScale_dense_le (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (dense : n ≤ 31*k) :
    wideLogScale n k t ≤ 4 + (n : ℝ)*n/t := by
  have ratio : (n : ℝ)/k ≤ 31 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast dense)
  have log : Real.log (1+(n : ℝ)/k) ≤ 5 := by
    have h := Real.log_le_log (by positivity : 0 < 1+(n : ℝ)/k)
      (by linarith : 1+(n : ℝ)/k ≤ 2^(5 : ℕ))
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [wideLogScale_log_le hn hk ht, log]

/-- A family's bit lower bound and the upper bound on its answer
alphabet cancel the number m of counters, leaving a rate per query. -/
theorem wide_log_count {m l N : ℕ} (hm : 0 < m) (bits : 2^(m*l) ≤ N^10)
    (count : (N : ℝ) ≤ (1+(t : ℝ)/m)^(2*m*q)) :
    (l : ℝ) ≤ 20*q*Real.logb 2 (1+(t : ℝ)/m) := by
  have cap : (2 : ℝ)^(m*l) ≤ ((1+(t : ℝ)/m)^(2*m*q))^10 :=
    (show (2 : ℝ)^(m*l) ≤ (N : ℝ)^10 by exact_mod_cast bits).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) count _)
  have rate := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) cap
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_pow, Real.logb_pow] at rate
  push_cast at rate
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
  nlinarith only [rate]

/-- When n ≥ 8k the rounded logarithm is at least four, so the additive
rounding error uses at most one quarter of that logarithm. -/
theorem wideLogScale_sparse_le (hk : 1 ≤ k) (ht : 0 < t) (pos : 1 ≤ q)
    (sparse : 8*k ≤ n)
    (count : (Nat.clog 2 (1+n/k) : ℝ) ≤ 20*q*Real.logb 2 (1+(t : ℝ)/(k*n))) :
    wideLogScale n k t ≤ 26*(q : ℝ) := by
  have hn : 0 < n := by omega
  have eight := (Nat.le_div_iff_mul_le hk).mpr sparse
  have four : 4 ≤ Nat.clog 2 (1+n/k) :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (show 2^3 < 1+n/k by omega)
  have low : 0 < Real.logb 2 (1+(t : ℝ)/(k*n)) :=
    Real.logb_pos (by norm_num) (lt_add_of_pos_right _ (by positivity))
  have ratio : Real.logb 2 (1+(n : ℝ)/k) / Real.logb 2 (1+(t : ℝ)/(k*n)) ≤ 25*q := by
    apply (div_le_iff₀ low).mpr
    have bits : (4 : ℝ) ≤ Nat.clog 2 (1+n/k) := by exact_mod_cast four
    nlinarith only [count,recovery_log_le_clog n hk,bits]
  have one : (1 : ℝ) ≤ q := by exact_mod_cast pos
  unfold wideLogScale
  linarith

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
