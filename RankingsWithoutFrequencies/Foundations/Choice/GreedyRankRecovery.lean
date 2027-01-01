module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRecoveryStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinUniform
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeRegime

/-! # One query scale for both support-size conventions -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

namespace WeakJoin

/-- Halving the number of available comparisons at most doubles the scale. -/
theorem recovery_budget {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (wide : k ≤ 2*t) :
    uniformBound n t ≤ 2111152 * recoveryScale n k := by
  have pos : 0 < t := by omega
  have half (a : ℕ) : a ⌈/⌉ t ≤ 2*(a ⌈/⌉ k) := by
    rw [ceilDiv_le_iff_le_mul pos]
    calc
      _ ≤ k*(a ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
      _ ≤ (2*t)*(a ⌈/⌉ k) := Nat.mul_le_mul_right _ wide
      _ = _ := by ring
  have depth : Nat.clog 2 (n ⌈/⌉ t) ≤ 1 + Nat.clog 2 (n ⌈/⌉ k) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_one]
    exact (half n).trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two _))
  have batches : 1 ≤ n*n ⌈/⌉ k := by
    have h : n*n ≤ k*(n*n ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
    by_contra! zero
    rw [show n*n ⌈/⌉ k = 0 by omega,mul_zero] at h
    nlinarith
  unfold uniformBound recoveryScale
  rw [Nat.mul_add n 1,Nat.mul_add n 1,mul_one]
  have l := Nat.mul_le_mul_left n depth
  rw [mul_add,mul_one] at l
  have r := half (n*n)
  omega

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Even width k cannot improve the order of the query scale. -/
theorem recovery_lower {k t q : ℕ} (hn : 32 ≤ Fintype.card V) (hk : 1 ≤ k)
    (ht : t ≤ k) (pos : 1 ≤ q)
    (fixed : Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A out => out = A) t q) :
    recoveryScale (Fintype.card V) k ≤ 60*q := by
  set n := Fintype.card V
  have reduce (s : ℕ) (hs : 1 ≤ s) (sn : 8*s ≤ n) (sk : s ≤ k) (cap : k ≤ n*n) :
      s*n*Nat.clog 2 (1+n/s) ≤ 24*(q*k) :=
    (greedyRankSlopeRegime k s t q hn hs sn sk cap fixed).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
  by_cases sparse : 8*k ≤ n
  · apply (min_le_right _ _).trans
    have h := reduce k hk sparse le_rfl (by nlinarith)
    have cover : n ⌈/⌉ k ≤ 1+n/k := by
      rw [ceilDiv_le_iff_le_mul hk, mul_add, mul_one]
      have rem := Nat.mod_add_div n k
      have small := Nat.mod_lt n hk
      omega
    have depth := Nat.clog_mono_right 2 cover
    have one : 1 ≤ Nat.clog 2 (1+n/k) :=
      Nat.clog_pos Nat.one_lt_two (by have := (Nat.le_div_iff_mul_le hk).mpr sparse; omega)
    have cost : n * Nat.clog 2 (1+n/k) ≤ 24*q := by
      apply Nat.le_of_mul_le_mul_left _ hk
      nlinarith only [h]
    nlinarith only [cost,Nat.mul_le_mul_left n (show 1 + Nat.clog 2 (n ⌈/⌉ k) ≤
      2 * Nat.clog 2 (1+n/k) by omega)]
  · apply (min_le_left _ _).trans
    rw [ceilDiv_le_iff_le_mul hk]
    by_cases cap : k ≤ n*n
    · let s := n/8
      have hs : 1 ≤ s := by unfold s; omega
      have sn : 8*s ≤ n := by unfold s; omega
      have h := reduce s hs sn (by unfold s; omega) cap
      have log : 4 ≤ Nat.clog 2 (1+n/s) := by
        have eight := (Nat.le_div_iff_mul_le hs).mpr sn
        exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (show 2^3 < 1+n/s by omega)
      have aux : n ≤ 10*s := by unfold s; omega
      nlinarith only [h,Nat.mul_le_mul_left (s*n) log,Nat.mul_le_mul_right n aux]
    · nlinarith [Nat.mul_le_mul_right k pos]

end WeakJoin

/-- Matching bounds throughout the interval from the appropriate uniform
width to the support size or size cap. -/
theorem greedyRankRecovery {V : Type*} [Fintype V] [LinearOrder V] : GreedyRankRecovery V := by
  intro k hn hk
  obtain ⟨known,cap⟩ := greedyRankJoinWidths (V := V) k hk
  have upper (w : ℕ) (W : Set (Finset (Equiv.Perm V))) (wide : k ≤ 2*w)
      (plan : Solves rankComparisonBit W (fun A out => out = A) w (uniformBound (Fintype.card V) w))
      (t : ℕ) (ht : w ≤ t) : Solves rankComparisonBit W (fun A out => out = A) t
        (2111152 * recoveryScale (Fintype.card V) k) := by
    obtain ⟨T,paths,ok⟩ := relax plan (recovery_budget (by omega) hk wide)
    exact ⟨T,fun r => ⟨(paths r).1,fun S h => ((paths r).2 S h).trans ht⟩,ok⟩
  constructor
  · intro room
    exact ⟨upper _ _ (by unfold knownWidth; split <;> omega) known,
      fun t q ht plan => recovery_lower hn hk ht (RankSlope.positive hk room plan) plan⟩
  · refine ⟨upper _ _ (by unfold capWidth; split <;> omega) cap,?_⟩
    rintro t q ht ⟨T,cost,ok⟩
    have fixed (j : ℕ) (hj : j ≤ k) : Solves (rankComparisonBit (V := V)) {A | A.card = j}
        (fun A out => out = A) t q :=
      ⟨T,cost,fun A ha => ok A ((show A.card = j from ha).le.trans hj)⟩
    have room : 1 < Nat.factorial (Fintype.card V) :=
      lt_of_lt_of_le (show 1 < Nat.factorial 2 by decide) (Nat.factorial_le (by omega))
    exact recovery_lower hn hk ht (RankSlope.positive le_rfl room (fixed 1 hk)) (fixed k le_rfl)

end RankingsWithoutFrequencies.Foundations.Choice
