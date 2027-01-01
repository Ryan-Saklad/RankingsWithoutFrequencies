module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRandomCount
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeTight
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Bounded-error lower bounds for the weak comparison oracle -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset MeasureTheory WeakBatch WeakJoin

variable {V S : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ]

private theorem absorb_error {N u : ℕ} (large : 12 ≤ N) (count : 2*N ≤ 3*2^u) :
    N^10 ≤ 2^(12*u) := by
  have bound := Nat.pow_le_pow_left count 6
  rw [mul_pow,mul_pow,← pow_mul] at bound
  have extra : 3^6 ≤ 2^6*N := by omega
  have fifth : N^5 ≤ 2^(u*6) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^6*N by omega)
    calc
      _ = 2^6*N^6 := by rw [mul_assoc,← pow_succ']
      _ ≤ 3^6*2^(u*6) := bound
      _ ≤ _ := Nat.mul_le_mul_right _ extra
  have sq := Nat.pow_le_pow_left fifth 2
  rw [← pow_mul,← pow_mul,show u*6*2 = 12*u by ring] at sq
  exact sq

/-- The ten-factor comparison lower bound becomes twelve under
two-thirds success, with an arbitrary probability law on the seed. -/
theorem greedyRankRandomSlope : GreedyRankRandomSlope V S μ := by
  intro k s t q hn hs sn sk cap W all plan
  obtain ⟨p,b,room,hb,fill,logs⟩ := greedyRankSlopeTightParameters _ k s hn hs sn sk cap
  have count := plan.slope_count all room
  have many : 12 ≤ (Nat.factorial b)^(p*s) := by
    have bp := room.2.2.1
    have pos : 1 ≤ p*s := by nlinarith
    calc
      _ ≤ Nat.factorial 4 := by decide
      _ ≤ Nat.factorial b := Nat.factorial_le hb
      _ = Nat.factorial b ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.factorial_pos _) pos
  have bits := (RankSlope.tight_entropy (s := s) hb fill logs).1.trans (absorb_error many count)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp bits

private theorem random_scale {k t q : ℕ} (hn : 32 ≤ Fintype.card V) (hk : 1 ≤ k)
    (ht : t ≤ k) (pos : 1 ≤ q)
    (plan : RandomRecovery μ (rankComparisonBit (V := V)) {A | A.card = k} t q) :
    recoveryScale (Fintype.card V) k ≤ 30*q := by
  set n := Fintype.card V
  have reduce (s : ℕ) (hs : 1 ≤ s) (sn : 8*s ≤ n) (sk : s ≤ k) (cap : k ≤ n*n) :
      s*n*Nat.clog 2 (1+n/s) ≤ 12*(q*k) :=
    (greedyRankRandomSlope (V := V) (μ := μ) k s t q hn hs sn sk cap
      {A | A.card = k} (fun _ h => h) plan).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q ht))
  by_cases sparse : 8*k ≤ n
  · have info := reduce k hk sparse le_rfl (by nlinarith)
    have bound : n*Nat.clog 2 (1+n/k) ≤ 12*q := by
      apply Nat.le_of_mul_le_mul_left _ hk
      nlinarith only [info]
    have cover : n ⌈/⌉ k ≤ 1+n/k :=
      (ceilDiv_le_iff_le_mul hk).mpr (by
        rw [mul_comm]
        exact ((Nat.div_lt_iff_lt_mul hk).mp (by omega : n/k < 1+n/k)).le)
    have one : 1 ≤ Nat.clog 2 (1+n/k) :=
      Nat.clog_pos Nat.one_lt_two (by have := (Nat.le_div_iff_mul_le hk).mpr sparse; omega)
    apply (min_le_right _ _).trans
    nlinarith only [bound,Nat.mul_le_mul_left n (show 1 + Nat.clog 2 (n ⌈/⌉ k) ≤
      2 * Nat.clog 2 (1+n/k) by have := Nat.clog_mono_right 2 cover; omega),pos]
  · apply (min_le_left _ _).trans
    rw [ceilDiv_le_iff_le_mul hk]
    by_cases cap : k ≤ n*n
    · let s := n/8
      have hs : 1 ≤ s := by unfold s; omega
      have sn : 8*s ≤ n := by unfold s; omega
      have count := reduce s hs sn (by unfold s; omega) cap
      have log : 4 ≤ Nat.clog 2 (1+n/s) := by
        have eight := (Nat.le_div_iff_mul_le hs).mpr sn
        exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (show 2^3 < 1+n/s by omega)
      have low : n ≤ 10*s := by unfold s; omega
      nlinarith only [count,Nat.mul_le_mul_left (s*n) log,Nat.mul_le_mul_right n low]
    · nlinarith [Nat.mul_le_mul_right k pos]

/-- Even randomized exact recovery with a one-third error allowance
has query cost at least B/30 for n ≥ 32 and widths up to k. -/
theorem greedyRankRandomCost : GreedyRankRandomCost V S μ := by
  intro k t q hn hk ht plan
  rcases plan with ⟨room, fixed⟩ | ⟨T, ok⟩
  · have pos := fixed.positive (k := k) (fun _ h => h) hk (by rwa [Fintype.card_perm])
    exact random_scale hn hk ht pos fixed
  · have fixed (j : ℕ) (hj : 1 ≤ j) (le : j ≤ k) :
        RandomRecovery μ (rankComparisonBit (V := V)) {A | A.card = j} t q := by
      refine ⟨T,fun A ha => ok A ?_⟩
      change A.card = j at ha
      exact ⟨card_pos.mp (by omega), by omega⟩
    have pos := (fixed 1 le_rfl hk).positive (k := 1) (fun _ h => h) le_rfl
      (by rw [Fintype.card_perm]; exact Nat.one_lt_factorial.mpr (by omega))
    exact random_scale hn hk ht pos (fixed k hk le_rfl)

end RankingsWithoutFrequencies.Foundations.Choice
