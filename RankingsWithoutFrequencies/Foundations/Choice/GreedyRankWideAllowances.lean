module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideEasy
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBatchStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Balancing parallel sorting depth against the width of the weak oracle -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset
open scoped Classical

variable {n k t y : ℕ} {V : Type*} [LinearOrder V] {C : ℝ}

/-- Allocate the integral part of the width per name and per
population member, with at least one comparison per name. -/
def wideAllowance (n k t : ℕ) := max 1 (t/(k*n))

theorem wideAllowance_pos (n k t : ℕ) : 1 ≤ wideAllowance n k t :=
  le_max_left _ _

theorem logb_allowance (hy : 1 ≤ y) : 1 ≤ Real.logb 2 (1+(y : ℝ)) := by
  have h : (1 : ℝ) ≤ y := by exact_mod_cast hy
  simpa only [Nat.cast_one] using
    logb_two_of_pow_le (x := 1+(y : ℝ)) 1 (by rw [pow_one]; linarith)

/-- Rounding the comparison allowance down loses at most a factor
two on its logarithmic scale. -/
theorem logb_width_le (hn : 0 < n) (hk : 0 < k) (t : ℕ) :
    Real.logb 2 (1+(t : ℝ)/(k*n)) ≤ 2*Real.logb 2 (1+(wideAllowance n k t : ℝ)) := by
  let y := wideAllowance n k t
  have fit : t < (y+1)*(k*n) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk hn)).mp
      (Nat.lt_succ_of_le (le_max_right _ _))
  have ratio : (t : ℝ)/(k*n) < y+1 :=
    (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast fit)
  have yp : (1 : ℝ) ≤ y := by exact_mod_cast wideAllowance_pos n k t
  have cmp : 1+(t : ℝ)/(k*n) ≤ (1+(y : ℝ))^2 := by nlinarith
  have bound := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) cmp
  rw [Real.logb_pow] at bound
  simpa only [Nat.cast_ofNat] using bound

/-- In the high-width case the chosen parallel stage fits in one
extension. Otherwise its width equals the initial kn allowance. -/
theorem wideAllowance_batches (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) :
    k*(n*wideAllowance n k t) ⌈/⌉ t ≤ k*n ⌈/⌉ t := by
  have prod := Nat.mul_pos hk hn
  have enough : k*n ≤ t*(k*n ⌈/⌉ t) := (ceilDiv_le_iff_le_mul ht).mp le_rfl
  have pos : 1 ≤ k*n ⌈/⌉ t := by
    by_contra! tiny
    rw [show k*n ⌈/⌉ t = 0 by omega,mul_zero] at enough
    omega
  unfold wideAllowance
  rcases max_choice 1 (t/(k*n)) with eq | eq <;> rw [eq]
  · simp
  · apply le_trans _ pos
    rw [ceilDiv_le_iff_le_mul ht, mul_one, ← Nat.mul_assoc]
    exact Nat.mul_div_le _ _

/-- Rounding the batch count up costs at most one additional round. -/
theorem wideBatch_rounding (ht : 0 < t) :
    (↑(k*n ⌈/⌉ t) : ℝ) ≤ 1 + 1/((t : ℝ)/(k*n)) := by
  have rounded := (rounded_ratio (k*n) ht).2.le
  rw [Nat.cast_mul] at rounded
  exact rounded.trans_eq (by rw [one_div, inv_div,add_comm])

/-- A short gap has fewer than (1+n/k)⁴ names. This permits a single
integer depth bound across all gaps and all realized rankings. -/
theorem ParallelSort.gap_depth (sort : ParallelSort V C) (hc : 0 < C)
    (hk : 0 < k) (kn : k ≤ n) (hy : 1 ≤ y) :
    ∃ d : ℕ, SmallGapSort V (n ⌈/⌉ k) y d ∧
      (d : ℝ) ≤ C * (1 + 4*Real.logb 2 (1+(n : ℝ)/k) / Real.logb 2 (1+(y : ℝ))) := by
  let a := 1+(n : ℝ)/k
  let H := Real.logb 2 (1+(y : ℝ))
  let R := Real.logb 2 a
  have hp : 0 < H := zero_lt_one.trans_le (logb_allowance hy)
  have large : 2 ≤ a := by
    have u : (1 : ℝ) ≤ (n : ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast kn)
    unfold a
    linarith
  have rp : 0 ≤ R := Real.logb_nonneg (by norm_num) (by linarith)
  have b : (↑(n ⌈/⌉ k) : ℝ) ≤ a := by
    unfold a
    rw [add_comm]
    exact (rounded_ratio n hk).2.le
  let D : ℝ := C*(1 + 4*R/H)
  refine ⟨⌊D⌋₊,?_,Nat.floor_le (show 0 ≤ D by unfold D; positivity)⟩
  intro U low high
  obtain ⟨T,ok⟩ := sort U y low hy
  have count : (U.card : ℝ) ≤ a^4 := by
    have cmp : (U.card : ℝ) ≤ 2 * (↑(n ⌈/⌉ k) : ℝ)^3 := by exact_mod_cast high.le
    exact (cmp.trans (mul_le_mul large (pow_le_pow_left₀ (Nat.cast_nonneg _) b 3)
      (by positivity) (by linarith))).trans_eq (by ring)
  have up : Real.logb 2 (U.card : ℝ) ≤ 4*R := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show 0 < (U.card : ℝ) by exact_mod_cast (show 0 < U.card by omega)) count
    rw [Real.logb_pow] at h
    simpa only [Nat.cast_ofNat] using h
  refine ⟨T,?_⟩
  intro r
  exact ⟨Nat.le_floor ((ok r).1.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right up hp.le) _) hc.le)),
      (ok r).2⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
