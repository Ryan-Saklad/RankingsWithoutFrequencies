module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideAllowances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Bounding the complete sparse strategy on the logarithmic scale -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

/-- Let x be the available width per name and per member. Up to one
round of rounding, each stage costs at most 1/x batches. H is the
logarithmic allowance actually used for sorting, and S the corresponding
unrounded logarithm. The two upper bounds on S handle both x ≤ 1 and
x ≥ 1 without splitting on x. -/
theorem sparse_round_bound {x R S H C u v d : ℝ} (hx : 0 < x)
    (hr : 1 ≤ R) (hs : 0 < S) (hh : 1 ≤ H) (hc : 0 < C)
    (linear : S ≤ 2*x) (logarithmic : S ≤ 2*H)
    (hu : u ≤ 1+1/x) (hv : v ≤ u)
    (hd : d ≤ C*(1 + 4*R/H)) (pos : 0 ≤ d) :
    67*u + v*d ≤ (134 + 18*C)*(1+R/S) := by
  have rp := zero_lt_one.trans_le hr
  have hp := zero_lt_one.trans_le hh
  have one : 1/x ≤ 2*(R/S) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hx hs]
    nlinarith only [linear, mul_le_mul_of_nonneg_right hr hx.le]
  have log : R/H ≤ 2*(R/S) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp hs]
    linarith only [mul_le_mul_of_nonneg_left logarithmic rp.le]
  have both : (1/x)*(R/H) ≤ 2*(R/S) := by
    rw [div_mul_div_comm,one_mul,← mul_div_assoc,div_le_div_iff₀ (mul_pos hx hp) hs]
    have bound : S ≤ 2*(x*H) := by
      linarith only [linear,mul_le_mul_of_nonneg_left hh hx.le]
    linarith only [mul_le_mul_of_nonneg_left bound rp.le]
  have base : u ≤ 2*(1+R/S) := by linarith only [hu,one]
  have sorting : v*d ≤ 18*C*(1+R/S) := by
    calc
      v*d ≤ (1+1/x)*(C*(1+4*R/H)) :=
        mul_le_mul (hv.trans hu) hd pos (by positivity)
      _ = C*(1 + 1/x + 4*(R/H) + 4*((1/x)*(R/H))) := by ring
      _ ≤ C*(18*(1+R/S)) := mul_le_mul_of_nonneg_left (by linarith only [one,log,both]) hc.le
      _ = _ := by ring
  linarith only [base,sorting]

variable {n k t d : ℕ} {C : ℝ}

/-- The full batch budget, including the choice of pivots and the
direct pair queries in large gaps, costs at most 1913(134+18C)Ψ. -/
theorem wideBatchBudget_le (hk : 0 < k) (kn : k ≤ n) (ht : 0 < t) (hc : 0 < C)
    (depth : (d : ℝ) ≤ C * (1 +
      4*Real.logb 2 (1+(n : ℝ)/k) / Real.logb 2 (1+(wideAllowance n k t : ℝ)))) :
    (wideBatchBudget n k t (wideAllowance n k t) d : ℝ) ≤
      wideUpperConstant C * wideLogScale n k t := by
  have hn := hk.trans_le kn
  have x : 0 < (t : ℝ)/(k*n) := by positivity
  have r := logb_allowance (by decide : 1 ≤ 1)
  have num : 1 ≤ Real.logb 2 (1+(n : ℝ)/k) := by
    refine r.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_)
    simp only [Nat.cast_one]
    exact add_le_add_right ((one_le_div (by positivity)).mpr (by exact_mod_cast kn)) _
  have s := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (lt_add_of_pos_right _ x)
  have bound := sparse_round_bound x num s (logb_allowance (wideAllowance_pos n k t)) hc
    (logb_two_linear x.le) (logb_width_le hn hk t) (wideBatch_rounding (k := k) (n := n) ht)
    (Nat.cast_le.mpr (wideAllowance_batches hn hk ht)) depth (Nat.cast_nonneg _)
  unfold wideBatchBudget wideUpperConstant wideLogScale
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  rw [mul_assoc (1913 : ℝ)]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
