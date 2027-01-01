module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOrdersStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCost

/-! # From the logarithmic scale to the four size regimes -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

variable {n k q : ℕ}

private theorem sparse_scale (hn : 2 ≤ n) (hk : 1 ≤ k) (small : k*k ≤ n) :
    (n : ℝ)*Real.logb 2 n ≤ 2*recoveryLogScale n k ∧
      2*recoveryLogScale n k ≤ 5*n*Real.logb 2 n := by
  have n₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have p : (0 : ℝ) < k := by linarith
  have hsq : (n : ℝ) ≤ ((n : ℝ)/k)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h : (k : ℝ)*k ≤ n := by exact_mod_cast small
    nlinarith only [mul_le_mul_of_nonneg_left h np.le]
  have l := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) np hsq
  rw [Real.logb_pow, Nat.cast_ofNat] at l
  have l' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos np p) (show (n : ℝ)/k ≤ 1 + (n : ℝ)/k by linarith)
  have base := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) n₂
  have u := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) (show 1+(n : ℝ)/k ≤ 2*n by linarith [div_le_self np.le kp])
  rw [Real.logb_mul (by norm_num) np.ne', Real.logb_self_eq_one (by norm_num)] at u
  rw [Real.logb_self_eq_one (by norm_num)] at base
  unfold recoveryLogScale
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l np.le, mul_le_mul_of_nonneg_left l' np.le]
  linarith only [mul_le_mul_of_nonneg_left u np.le,
    mul_le_mul_of_nonneg_left base np.le, n₂]

private theorem dense_lower (hn : 2 ≤ n) (lower : recoveryLogScale n k ≤ 20*(q : ℝ))
    (dense : n ≤ k) : n*n ≤ 20*k*q := by
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have small : (n : ℝ)/k ≤ 1 := (div_le_one kp).mpr (by exact_mod_cast dense)
  have chord := logb_chord (m := 1) (by positivity) (by norm_num) (by norm_num) small
    (by norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)])
  have le : (n : ℝ)*n ≤ 20*k*q := by
    unfold recoveryLogScale at lower
    have h : (n : ℝ)*n/k ≤ 20*q := by
      rw [mul_div_assoc]
      linarith only [lower, mul_le_mul_of_nonneg_left chord (Nat.cast_nonneg (α := ℝ) n)]
    linarith only [(div_le_iff₀ kp).mp h]
  exact_mod_cast le

/-- The absolute lower and two strategy upper bounds suffice for all
the stated regimes, independent of the ranking representation. -/
theorem queryRegimes_of_bounds (hn : 2 ≤ n) (hk : 1 ≤ k)
    (lower : recoveryLogScale n k ≤ 20*(q : ℝ))
    (upper : (q : ℝ) ≤ 5739*recoveryLogScale n k)
    (pairs : q ≤ 1913*(n*n ⌈/⌉ k)) : QueryRegimes n k q := by
  have pos : 1 ≤ q := by
    have h : 1 ≤ recoveryLogScale n k := le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg n) (Real.logb_nonneg (by norm_num) (by
        exact le_add_of_nonneg_right (by positivity))))
    by_contra! bad
    rw [show q = 0 by omega, Nat.cast_zero] at lower
    linarith
  refine ⟨pos,lower,upper,?_,?_,?_,?_⟩
  · intro hs
    obtain ⟨a,b⟩ := sparse_scale hn hk hs
    constructor <;> linarith only [a,b,upper,lower,Nat.cast_nonneg (α := ℝ) q]
  · intro he
    subst k
    have p : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    unfold recoveryLogScale at lower
    rw [div_self p, one_add_one_eq_two,Real.logb_self_eq_one (by norm_num),mul_one,
      add_comm] at lower
    refine ⟨by exact_mod_cast lower,pairs.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact (ceilDiv_le_iff_le_mul hk).mpr le_rfl
  · intro hd hu
    refine ⟨dense_lower hn lower hd,?_⟩
    have round : k*(n*n ⌈/⌉ k) ≤ 2*(n*n) := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.mul_div_le _ _).trans (by omega)
    nlinarith only [Nat.mul_le_mul_left k pairs,round]
  · intro hu
    have : n*n ⌈/⌉ k ≤ 1 := (ceilDiv_le_iff_le_mul hk).mpr (by simpa)
    omega

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
