module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideScale
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCostStatement
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Three times the logarithmic scale suffices for the extension rounds -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

/-- A linear lower bound on the logarithm at b extends leftwards to
every point of the interval from zero to b by concavity. -/
theorem logb_chord {x b m : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hm : 0 ≤ m)
    (le : x ≤ b) (atEnd : b ≤ m * Real.logb 2 (1+b)) :
    x ≤ m * Real.logb 2 (1+x) := by
  have u : 0 ≤ x/b := div_nonneg hx hb.le
  have v : 0 ≤ 1 - x/b := sub_nonneg.mpr ((div_le_one hb).mpr le)
  have conc := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+b ∈ Set.Ioi (0 : ℝ) from by simp; linarith)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one)
    u v (by ring)
  have mul : x/b*b = x := div_mul_cancel₀ _ hb.ne'
  have identity : x/b*(1+b)+(1-x/b)*1 = 1+x := by linarith
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero,identity] at conc
  have lower : x/b * Real.logb 2 (1+b) ≤ Real.logb 2 (1+x) := by
    unfold Real.logb
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right conc (Real.log_nonneg (by norm_num))
  calc
    x = x/b*b := mul.symm
    _ ≤ x/b*(m * Real.logb 2 (1+b)) := mul_le_mul_of_nonneg_left atEnd u
    _ = m*(x/b * Real.logb 2 (1+b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower hm

/-- A power of two gives an integral lower bound on the logarithm. -/
theorem logb_two_of_pow_le {x : ℝ} (d : ℕ) (h : (2 : ℝ)^d ≤ x) :
    (d : ℝ) ≤ Real.logb 2 x := by
  have b := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (2 : ℝ)^d by positivity) h
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using b

variable {n k t : ℕ}

/-- Width k/2 already pays for all pair comparisons within ⌈n²/k⌉
extensions. At n/k ≤ 8 this takes at most 3G rounds. -/
theorem all_pairs_rounds_le (hk : 1 ≤ k) (width : k ≤ 2*t)
    (small : (n : ℝ)/k ≤ 8) :
    (↑(n.choose 2 ⌈/⌉ t) : ℝ) ≤ 3 * recoveryLogScale n k := by
  have ht : 0 < t := by omega
  have count : n.choose 2 ⌈/⌉ t ≤ n*n ⌈/⌉ k := by
    rw [ceilDiv_le_iff_le_mul ht,Nat.choose_two_right]
    have h := ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans
      ((ceilDiv_le_iff_le_mul hk).mp (le_refl (n*n ⌈/⌉ k)))).trans
        (Nat.mul_le_mul_right _ width)
    rw [Nat.mul_assoc] at h
    omega
  have chord := logb_chord (x := (n : ℝ)/k) (b := 8) (m := 3)
    (by positivity) (by norm_num) (by norm_num) small (by
      have h := logb_two_of_pow_le (x := 1+8) 3 (by norm_num)
      norm_num at h
      norm_num
      linarith)
  have len := (rounded_ratio (n*n) hk).2
  rw [Nat.cast_mul,mul_div_assoc] at len
  refine (Nat.cast_le.mpr count).trans (len.le.trans ?_)
  unfold recoveryLogScale
  linarith [mul_le_mul_of_nonneg_left chord (show 0 ≤ (n : ℝ) by positivity)]

/-- At n/k ≥ 8 the logarithm is at least three. This absorbs the
initial list and rounding of the number of merge levels. -/
theorem grouped_rounds_le (hn : 1 ≤ n) (hk : 1 ≤ k)
    (large : 8 ≤ (n : ℝ)/k) :
    (↑(n + 2*(n-1)*Nat.clog 2 (n ⌈/⌉ k)) : ℝ) ≤ 3 * recoveryLogScale n k := by
  have h := logb_two_of_pow_le (x := 1+(n : ℝ)/k) 3 (by norm_num; linarith)
  norm_num at h
  have step := (rounded_bits hn hk).2
  have cost : (1 : ℝ) + 2 * Nat.clog 2 (n ⌈/⌉ k) ≤
      3 * Real.logb 2 (1+(n : ℝ)/k) := by linarith
  have weaken := Nat.cast_le (α := ℝ) |>.mpr
    (Nat.add_le_add_left (Nat.mul_le_mul_right (Nat.clog 2 (n ⌈/⌉ k))
      (Nat.mul_le_mul_left 2 (Nat.sub_le n 1))) n)
  refine weaken.trans ?_
  push_cast
  unfold recoveryLogScale
  linarith [mul_le_mul_of_nonneg_left cost (show 0 ≤ (n : ℝ) by positivity)]

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
