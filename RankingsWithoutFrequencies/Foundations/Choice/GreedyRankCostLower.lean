module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostLowerStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostSingle
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeTight
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeRegime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # A uniform lower bound on the number of weak comparison queries

Use the slope family for n ≥ 32, a single variable ranking for 5 ≤ n < 32,
and the existence of two populations for the remaining small cases.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin

namespace WeakJoin

variable {n k q : ℕ}

/-- Rounding n/k down inside the logarithm and the logarithm up costs
at most one extra bit. -/
theorem recovery_log_le_clog (n : ℕ) (hk : 1 ≤ k) :
    Real.logb 2 (1+(n : ℝ)/k) ≤ 1 + (Nat.clog 2 (1+n/k) : ℝ) := by
  let l := Nat.clog 2 (1+n/k)
  have up : n < (1+n/k)*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  have count : n ≤ 2^l*k := up.le.trans (Nat.mul_le_mul_right k
    (Nat.le_pow_clog Nat.one_lt_two _))
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have real : (n : ℝ)/k ≤ (2 : ℝ)^l := (div_le_iff₀ pos).mpr (by exact_mod_cast count)
  have first : (1 : ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.logb 2 ((2 : ℝ)^(1+l)) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      rw [pow_add, pow_one]
      linarith
    _ = _ := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      simp [l]

private theorem dense_cost (hk : 1 ≤ k) (pos : 1 ≤ q)
    (count : n*n ≤ 13*(q*k)) :
    recoveryLogScale n k ≤ 20*(q : ℝ) ∧ recoveryScale n k ≤ 25*q := by
  constructor
  · have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
    have qpos : 1 ≤ (q : ℝ) := by exact_mod_cast pos
    have ratio : (n : ℝ) * ((n : ℝ)/k) ≤ 13*q := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ kpos).mpr
      rw [mul_assoc]
      exact_mod_cast count
    have bound := mul_le_mul_of_nonneg_left
      (logb_two_add_one_le (show 0 ≤ (n : ℝ)/k by positivity)) (Nat.cast_nonneg n)
    unfold recoveryLogScale
    nlinarith only [ratio, qpos, bound]
  · apply (min_le_left _ _).trans
    rw [ceilDiv_le_iff_le_mul hk]
    nlinarith only [count, Nat.zero_le (q*k)]

/-- The sparse-regime information bound controls both query scales. -/
theorem sparse_cost (hk : 1 ≤ k) (sparse : 8*k ≤ n)
    (count : n*Nat.clog 2 (1+n/k) ≤ 10*q) :
    recoveryLogScale n k ≤ 20*(q : ℝ) ∧ recoveryScale n k ≤ 25*q := by
  let l := Nat.clog 2 (1+n/k)
  have eight := (Nat.le_div_iff_mul_le hk).mpr sparse
  have bits : 4 ≤ l := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
    (show 2^3 < 1+n/k by omega)
  have low : 4*n ≤ n*Nat.clog 2 (1+n/k) :=
    (mul_comm 4 n).trans_le (Nat.mul_le_mul_left n bits)
  have slim : 1 + n*(1+Nat.clog 2 (1+n/k)) ≤ 20*q := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  constructor
  · have cost : (1 : ℝ) + n*(1+(Nat.clog 2 (1+n/k) : ℝ)) ≤ 20*q := by exact_mod_cast slim
    exact (add_le_add_right (mul_le_mul_of_nonneg_left
      (recovery_log_le_clog n hk) (Nat.cast_nonneg n)) (1 : ℝ)).trans cost
  · have cover : n ⌈/⌉ k ≤ 1+n/k :=
      (ceilDiv_le_iff_le_mul hk).mpr (by
        rw [mul_comm]
        exact ((Nat.div_lt_iff_lt_mul hk).mp (by omega : n/k < 1+n/k)).le)
    apply (min_le_right _ _).trans
    have length := Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.clog_mono_right 2 cover) 1)
    omega

private theorem tiny_cost (hk : 1 ≤ k) (pos : 1 ≤ q) (small : n ≤ 4) :
    recoveryLogScale n k ≤ 20*(q : ℝ) ∧ recoveryScale n k ≤ 25*q := by
  constructor
  · have qpos : 1 ≤ (q : ℝ) := by exact_mod_cast pos
    have nle : (n : ℝ) ≤ 4 := by exact_mod_cast small
    have kle : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have smallReal := div_le_self (Nat.cast_nonneg (α := ℝ) n) kle
    have log : Real.logb 2 (1+(n : ℝ)/k) ≤ 3 := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by positivity : 0 < 1+(n : ℝ)/k) (by linarith : 1+(n : ℝ)/k ≤ 2^(3 : ℕ))
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
      norm_num at h
      exact h
    unfold recoveryLogScale
    nlinarith only [mul_le_mul_of_nonneg_left log (Nat.cast_nonneg n), nle, qpos]
  · apply (min_le_left _ _).trans
    rw [ceilDiv_le_iff_le_mul hk]
    nlinarith [Nat.mul_le_mul small small,Nat.mul_le_mul hk pos]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A positive query budget together with correctness on the exact-size
class suffices for the lower bound, even if the ambient class is larger. -/
theorem recovery_cost_lower {t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) (pos : 1 ≤ q)
    (fixed : Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A E => E = A) t q) :
    recoveryLogScale (Fintype.card V) k ≤ 20*(q : ℝ) ∧
      recoveryScale (Fintype.card V) k ≤ 25*q := by
  set n := Fintype.card V
  by_cases tiny : n ≤ 4
  · exact tiny_cost hk pos tiny
  by_cases cap : k ≤ n*n
  · by_cases large : 32 ≤ n
    · have info (s : ℕ) (hs : 1 ≤ s) (sn : 8*s ≤ n) (sk : s ≤ k) :=
        greedyRankSlopeTight (V := V) k s t q large hs sn sk cap
          {A | A.card = k} (fun _ h => h) fixed
      by_cases sparse : 8*k ≤ n
      · apply sparse_cost hk sparse
        apply Nat.le_of_mul_le_mul_left _ hk
        nlinarith only [(info k hk sparse le_rfl).1,Nat.mul_le_mul_left q ht]
      · let s := n/8
        have hs : 1 ≤ s := by unfold s; omega
        have sn : 8*s ≤ n := by unfold s; omega
        have low : n ≤ 10*s := by unfold s; omega
        apply dense_cost hk pos
        nlinarith only [(info s hs sn (by unfold s; omega)).2, Nat.mul_le_mul_left q ht,
          Nat.mul_le_mul_right n low, Nat.zero_le (q*k)]
    · have bound := RankSlope.small_count (by omega) (by omega) hk cap fixed
      exact dense_cost hk pos (bound.trans (Nat.mul_le_mul_left 13 (Nat.mul_le_mul_left q ht)))
  · apply dense_cost hk pos
    nlinarith only [lt_of_not_ge cap,Nat.mul_le_mul_right k pos,Nat.zero_le (q*k)]

end WeakJoin

/-- Every deterministic exact strategy, with a known size or a cap,
requires at least G/20 queries at width at most k. -/
theorem greedyRankCostLower {V : Type*} [Fintype V] [LinearOrder V] : GreedyRankCostLower V := by
  intro k t q hn hk ht plan
  rcases plan with ⟨room, fixed⟩ | ⟨T, cost, ok⟩
  · exact recovery_cost_lower hk ht (RankSlope.positive hk room fixed) fixed
  · have fixed (j : ℕ) (hj : 1 ≤ j) (le : j ≤ k) :
        Solves (rankComparisonBit (V := V)) {A | A.card = j} (fun A E => E = A) t q := by
      refine ⟨T,cost,fun A ha => ok A ?_⟩
      change A.card = j at ha
      exact ⟨card_pos.mp (by omega), by omega⟩
    have room : 1 < Nat.factorial (Fintype.card V) := Nat.one_lt_factorial.mpr hn
    exact recovery_cost_lower hk ht (RankSlope.positive le_rfl room (fixed 1 le_rfl hk))
      (fixed k hk le_rfl)

end RankingsWithoutFrequencies.Foundations.Choice
