module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideLowerStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideThresholdLowerStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidth
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSlope
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Weak ranking queries at and above the uniform width threshold

The score alphabet gives a logarithmic lower bound when there are few
rankings. The bit counts for one variable ranking or for the slope
family handle the remaining cases.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V] {s k t q : ℕ}

/-- The win-count alphabet limits the number of bits obtainable per
slope and name, even if the width exceeds the size of the support. -/
theorem RankSlope.wide_log (hn : 32 ≤ Fintype.card V)
    (hs : 1 ≤ s) (sn : 8*s ≤ Fintype.card V) (sk : s ≤ k)
    (cap : k ≤ Fintype.card V * Fintype.card V)
    (W : Set (Finset (Equiv.Perm V))) (all : ∀ A, A.card = k → A ∈ W)
    (plan : Solves rankComparisonBit W (fun A out => out = A) t q) :
    (Nat.clog 2 (1+Fintype.card V/s) : ℝ) ≤
      20*q*Real.logb 2 (1+(t : ℝ)/(s*Fintype.card V)) := by
  obtain ⟨p,b,room,hb,fill,logs⟩ :=
    greedyRankSlopeTightParameters _ k s hn hs sn sk cap
  have bits := (RankSlope.tight_entropy (s := s) hb fill logs).1
  have count := greedyRankWideSlope (V := V) p b s k t q hs room W all plan
  have pos : 0 < s * Fintype.card V := Nat.mul_pos hs (by omega)
  have rate := wide_log_count (t := t) (q := q) pos bits (by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact count)
  rwa [Nat.cast_mul] at rate

private theorem dense_width_count (hk : 1 ≤ k) (ht : k ≤ 2*t) (pos : 1 ≤ q)
    (fixed : Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A E => E = A) t q)
    (dense : Fintype.card V < 32 ∨ Fintype.card V < 8*k) :
    Fintype.card V * Fintype.card V ≤ 16*(q*t) := by
  set n := Fintype.card V
  have width : 0 < t := by omega
  have slots : 0 < q*t := Nat.mul_pos pos width
  by_cases cap : k ≤ n*n
  · by_cases tiny : n ≤ 4
    · nlinarith only [Nat.mul_le_mul tiny tiny,slots]
    by_cases small : n < 32
    · exact (RankSlope.small_count (by omega) small hk cap fixed).trans
        (Nat.mul_le_mul_right _ (by decide : 13 ≤ 16))
    let s := n/8
    have hs : 1 ≤ s := by unfold s; omega
    have sn : 8*s ≤ n := by unfold s; omega
    have low : n ≤ 10*s := by unfold s; omega
    have bound := (greedyRankSlopeTight (V := V) k s t q (by omega) hs sn (by omega)
      cap {A | A.card = k} (fun _ h => h) fixed).2
    nlinarith only [bound,Nat.mul_le_mul_right n low,slots]
  · have le := Nat.mul_le_mul_right t pos
    omega

/-- A positive budget and exact recovery on the size-k class imply
Ψ ≤ 26q for all n ≥ 1, k ≥ 1 and widths t ≥ k/2. -/
theorem WeakJoin.wide_cost_lower (hn : 0 < Fintype.card V) (hk : 1 ≤ k)
    (ht : k ≤ 2*t) (pos : 1 ≤ q)
    (fixed : Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A E => E = A) t q) :
    wideLogScale (Fintype.card V) k t ≤ 26*(q : ℝ) := by
  set n := Fintype.card V
  have width : 0 < t := by omega
  by_cases dense : n < 32 ∨ n < 8*k
  · have count := dense_width_count hk ht pos fixed dense
    have ratio : (n : ℝ)*n/t ≤ 16*q := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_assoc]
      exact_mod_cast count
    have one : (1 : ℝ) ≤ q := by exact_mod_cast pos
    have upper := wideLogScale_dense_le hn hk width (by omega)
    linarith only [ratio,one,upper]
  · have large : 32 ≤ n := by omega
    have sparse : 8*k ≤ n := by omega
    have cap : k ≤ n*n := by nlinarith
    exact wideLogScale_sparse_le hk width pos sparse
      (RankSlope.wide_log large hk sparse le_rfl cap {A | A.card = k} (fun _ h => h) fixed)

/-- Under a positive cap the singleton subclass forces a positive
budget, even when the exact-size subclass is empty or a singleton. -/
theorem WeakJoin.wide_cap_cost_lower (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k)
    (ht : k ≤ 2*t) (plan : Solves (rankComparisonBit (V := V))
      {A | A.Nonempty ∧ A.card ≤ k} (fun A E => E = A) t q) :
    wideLogScale (Fintype.card V) k t ≤ 26*(q : ℝ) := by
  obtain ⟨T,cost,ok⟩ := plan
  have fixed (j : ℕ) (hj : 1 ≤ j) (le : j ≤ k) :
      Solves (rankComparisonBit (V := V)) {A | A.card = j} (fun A E => E = A) t q := by
    refine ⟨T,cost,fun A ha => ok A ?_⟩
    change A.card = j at ha
    exact ⟨card_pos.mp (by omega), by omega⟩
  have room : 1 < Nat.factorial (Fintype.card V) := Nat.one_lt_factorial.mpr hn
  exact wide_cost_lower (by omega) hk ht
    (RankSlope.positive le_rfl room (fixed 1 le_rfl hk)) (fixed k hk le_rfl)

/-- The same uniform logarithmic lower bound holds for both a known
size below n! and an upper bound on the size of a nonempty population. -/
theorem greedyRankWideLower : GreedyRankWideLower V := by
  intro k t q hn hk ht plan
  apply le_trans _ (mul_le_mul_of_nonneg_right (by norm_num : (26 : ℝ) ≤ 50)
    (Nat.cast_nonneg q))
  rcases plan with ⟨room,fixed⟩ | capped
  · exact wide_cost_lower (by omega) hk ht (RankSlope.positive hk room fixed) fixed
  · exact wide_cap_cost_lower hn hk ht capped

/-- The uniform thresholds for known and capped size both imply
the half-size condition used by the lower bound. -/
theorem greedyRankWideThresholdLower : GreedyRankWideThresholdLower V := by
  intro k hn hk
  constructor
  · intro room t q legal fixed
    have half := knownWidth_le_iff.mp legal
    exact wide_cost_lower (by omega) hk (by omega) (RankSlope.positive hk room fixed) fixed
  · intro t q legal capped
    have half := capWidth_le_iff.mp legal
    exact wide_cap_cost_lower hn hk (by omega) capped

end RankingsWithoutFrequencies.Foundations.Choice
