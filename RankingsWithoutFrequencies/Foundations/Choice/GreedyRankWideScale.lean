module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideScaleStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Comparing the two scales without a lower bound on population density -/

namespace RankingsWithoutFrequencies.Foundations.Choice

namespace WeakJoin

variable {n k : ℕ}

/-- The rounded ratio lies within one unit of the real ratio. -/
theorem rounded_ratio (a : ℕ) (hk : 1 ≤ k) :
    (a : ℝ) / k ≤ (↑(a ⌈/⌉ k) : ℝ) ∧ (↑(a ⌈/⌉ k) : ℝ) < (a : ℝ) / k + 1 := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · apply (div_le_iff₀ kp).mpr
    rw [mul_comm]
    exact_mod_cast (ceilDiv_le_iff_le_mul hk).mp (le_refl (a ⌈/⌉ k))
  · have e : a ⌈/⌉ k ≤ ⌈(a : ℝ) / k⌉₊ := by
      apply (ceilDiv_le_iff_le_mul hk).mpr
      have b := (div_le_iff₀ kp).mp (Nat.le_ceil ((a : ℝ) / k))
      rw [mul_comm] at b
      exact_mod_cast b
    exact lt_of_le_of_lt (Nat.cast_le.mpr e) (Nat.ceil_lt_add_one (by positivity))

theorem rounded_bits (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Real.logb 2 (1 + (n : ℝ) / k) ≤ 1 + (Nat.clog 2 (n ⌈/⌉ k) : ℝ) ∧
    (Nat.clog 2 (n ⌈/⌉ k) : ℝ) < 1 + Real.logb 2 (1 + (n : ℝ) / k) := by
  let b := n ⌈/⌉ k
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨(lo : (n : ℝ) / k ≤ b), (hi : (b : ℝ) < (n : ℝ) / k + 1)⟩ := rounded_ratio n hk
  have bp : 0 < (b : ℝ) := lt_of_lt_of_le (by positivity) lo
  have one : (1 : ℝ) ≤ b := by
    have : 0 < b := by exact_mod_cast bp
    exact_mod_cast this
  constructor
  · have up : (b : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 b) := by
      exact_mod_cast Nat.le_pow_clog Nat.one_lt_two b
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (1 + Nat.clog 2 b)) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        rw [pow_add, pow_one]
        linarith
      _ = _ := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        simp [b]
  · have clog : ⌈Real.logb 2 b⌉₊ = Nat.clog 2 b := by
      simpa using Real.natCeil_logb_natCast 2 b
    have aux := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) one)
    rw [clog] at aux
    have bound := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) bp hi.le
    rw [add_comm ((n : ℝ) / k)] at bound
    change (Nat.clog 2 b : ℝ) < _
    linarith

/-- On the unit interval the logarithm controls the unrounded size ratio. -/
private theorem ratio_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x ≤ 2 * Real.logb 2 (1 + x) := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ (by linarith : 0 < x + 2)).mp (Real.le_log_one_add_of_nonneg hx)
  have a := mul_le_mul_of_nonneg_left hu
    (Real.log_nonneg (by linarith : 1 ≤ 1 + x))
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hx
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ lp]
  nlinarith

/-- The comparison is uniform over all positive integer parameters, even
when the population bound is greater than the number of names. -/
theorem recoveryScale_compare (hn : 1 ≤ n) (hk : 1 ≤ k) :
    recoveryLogScale n k ≤ 3 * (recoveryScale n k : ℝ) ∧
      (recoveryScale n k : ℝ) ≤ 3 * recoveryLogScale n k := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have np' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let x := (n : ℝ) / k
  let d := (↑(n * n ⌈/⌉ k) : ℝ)
  let c := (Nat.clog 2 (n ⌈/⌉ k) : ℝ)
  have xp : 0 < x := div_pos np kp
  have cn : 0 ≤ c := by unfold c; positivity
  have edges : n * x ≤ d ∧ d < n * x + 1 := by
    have a := rounded_ratio (n*n) hk
    rw [Nat.cast_mul, mul_div_assoc] at a
    exact a
  have dp : 1 ≤ d := by
    have pos : 0 < d := (mul_pos np xp).trans_le edges.1
    unfold d at pos ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp pos)
  obtain ⟨(l : Real.logb 2 (1+x) ≤ 1+c), (u : c < 1 + Real.logb 2 (1+x))⟩ :=
    rounded_bits hn hk
  unfold recoveryLogScale recoveryScale
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  change 1 + n * Real.logb 2 (1+x) ≤ 3 * min d (n * (1+c)) ∧
    min d (n * (1+c)) ≤ 3 * (1 + n * Real.logb 2 (1+x))
  constructor
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_left (logb_two_add_one_le xp.le) np.le
      nlinarith only [edges.1, dp, h]
    · nlinarith only [mul_le_mul_of_nonneg_left l np.le, np', mul_nonneg np.le cn]
  · rcases le_total x 1 with small | large
    · apply (min_le_left _ _).trans
      have h := mul_le_mul_of_nonneg_left (ratio_bound xp.le small) np.le
      have e := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : 1 ≤ 1+x)
      nlinarith only [edges.2, h, mul_nonneg np.le e]
    · apply (min_le_right _ _).trans
      have b := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 1+x)
      rw [Real.logb_self_eq_one (by norm_num)] at b
      nlinarith only [mul_le_mul_of_nonneg_left b np.le, mul_lt_mul_of_pos_left u np]

end WeakJoin

/-- Uniform equivalence of the integer and real recovery scales. -/
theorem greedyRankWideScale : GreedyRankWideScale := @WeakJoin.recoveryScale_compare

end RankingsWithoutFrequencies.Foundations.Choice
