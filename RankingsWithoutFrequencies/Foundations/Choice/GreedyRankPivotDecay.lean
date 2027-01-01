module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Summable costs of long blocks

For a block of length `m = 2^i*b^2`, the variance contribution per name
is bounded by `m^5 exp(-m/b)`. Writing `x = 2^i*b`, one has
`2^i m^5 ≤ x^10`. The exponential dominates eight times that power for
`x ≥ 40`, giving a geometric majorant from the first term on.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.PivotSelection

open Finset

private theorem pow_ten_le_exp {x : ℝ} (hx : 40 ≤ x) : 8 * x^10 ≤ Real.exp x := by
  have hbase : 8 * (40:ℝ)^10 ≤ Real.exp 40 := by
    have he : Real.exp 40 = Real.exp 1 ^ 40 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [he]
    exact (show 8 * (40:ℝ)^10 ≤ (27/10 : ℝ)^40 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 40)
  have ha : x/40 ≤ Real.exp (x/40 - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (x/40 - 1)
  calc
    8 * x^10 = (8*40^10) * (x/40)^10 := by ring
    _ ≤ Real.exp 40 * Real.exp (x/40-1)^10 :=
      mul_le_mul hbase (pow_le_pow_left₀ (by linarith) ha _) (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp x := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
      norm_num
      linarith

theorem omission_rate {b : ℕ} (hb : 40 ≤ b) :
    0 ≤ 1-1/(b:ℝ) ∧ 1-1/(b:ℝ) ≤ 1 := by
  have h : (40:ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨sub_nonneg.mpr ((div_le_one (by linarith : 0 < (b:ℝ))).mpr (by linarith)),
    sub_le_self _ (by positivity)⟩

/-- Probability that a block of `m` names contains no pivot when the pivot
probability is `1/b`. -/
theorem omission_pow_le_exp {b : ℕ} (hb : 40 ≤ b) (m : ℕ) :
    (1-1/(b:ℝ))^m ≤ Real.exp (-(m:ℝ)/b) := by
  have h : 1-1/(b:ℝ) ≤ Real.exp (-1/(b:ℝ)) := by
    rw [sub_eq_add_neg, add_comm, ← neg_div]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (omission_rate hb).1 h m).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- At the dyadic block lengths, each variance contribution per name
is at most `2^(-i)/8`. -/
theorem dyadic_decay {b : ℕ} (hb : 40 ≤ b) (i : ℕ) :
    let m : ℕ := 2^i*b^2
    (m : ℝ)^5 * (1-1/(b:ℝ))^m ≤ (1/8) * (1/2 : ℝ)^i := by
  intro m
  have hb' : (40:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b:ℝ) := by linarith
  have hi : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hx : 40 ≤ (2:ℝ)^i*b := hb'.trans (le_mul_of_one_le_left hb0.le hi)
  have hsize : (2:ℝ)^i * (m:ℝ)^5 ≤ ((2:ℝ)^i*b)^10 := by
    calc
      _ ≤ ((2:ℝ)^i)^5 * (m:ℝ)^5 := mul_le_mul_of_nonneg_right
        (le_self_pow₀ hi (by decide)) (by positivity)
      _ = _ := by unfold m; push_cast; ring
  have he : -(m:ℝ)/b = -((2:ℝ)^i*b) := by
    unfold m
    push_cast
    field_simp
  have h := omission_pow_le_exp hb m
  rw [he, Real.exp_neg] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)^5)).trans ?_
  rw [← div_eq_mul_inv, one_div_pow, one_div_mul_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  calc
    _ = 8 * (2^i * (m:ℝ)^5) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ) ≤ 8)).trans
      (pow_ten_le_exp hx)

/-- Across any finite initial range of the dyadic scales, the majorant
uses at most a quarter of the total squared budget per name and word. -/
theorem dyadic_sum_le (N : ℕ) : (∑ i ∈ range N, 1/8 * (1/2 : ℝ)^i) ≤ 1/4 := by
  rw [← mul_sum]
  have h := geom_sum_mul_neg (1/2 : ℝ) N
  linarith only [h, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) N]

/-- An exponent outside the first `n` scales cannot occur on `n` names. -/
theorem scale_lt_card {b n i : ℕ} (hb : 40 ≤ b) (h : 2^i*b^2 ≤ n) : i < n :=
  (Nat.lt_two_pow_self (n := i)).trans_le
    ((Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < b) 2)).trans h)

end RankingsWithoutFrequencies.Foundations.Choice.PivotSelection
