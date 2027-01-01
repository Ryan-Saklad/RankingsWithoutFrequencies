module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeTightStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeRegimeParameters
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A dyadic grid filling at least four fifths of the names

One spare name suffices for padding whenever n ≥ 33. At n = 32 the
eight-by-four grid fits exactly and its families leave room for padding.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

namespace RankSlope

private theorem dyadic_lt {d : ℕ} (pos : 1 < d) : 2^Nat.clog 2 d < 2*d := by
  have h := Nat.pow_pred_clog_lt_self 2 pos
  conv => lhs; rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos Nat.one_lt_two pos), pow_succ']
  exact Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two

private theorem fourth_power {n s b : ℕ} (hs : 1 ≤ s) (sn : 8*s ≤ n)
    (hb : 4 ≤ b) (fit : n/s ≤ 4*(b+1)*(b+1)) :
    2^Nat.clog 2 (1+n/s) ≤ b^4 := by
  have pos : 8 ≤ n/s := (Nat.le_div_iff_mul_le hs).mpr sn
  have a : 4*b ≤ b*b := Nat.mul_le_mul_right b hb
  have big : 16 ≤ b*b := Nat.mul_le_mul hb hb
  have b4 : 16*(b*b) ≤ b^4 := by
    rw [show b^4 = b*b*(b*b) by ring]
    exact Nat.mul_le_mul_right _ big
  nlinarith only [dyadic_lt (show 1 < 1+n/s by omega), fit, a, big, b4]

private theorem tight_grid {n s p : ℕ} (hn : 33 ≤ n) (sn : 8*s ≤ n)
    (small : p < 2 * max s (Nat.sqrt (n-1)+1))
    (dyad : p = 2^Nat.clog 2 (max s (Nat.sqrt (n-1)+1))) :
    4*p < n := by
  by_cases lo : n ≤ 64
  · have root : Nat.sqrt (n-1) < 8 := Nat.sqrt_lt.mpr (by omega)
    have d : max s (Nat.sqrt (n-1)+1) ≤ 2^3 := by omega
    have bound : p ≤ 2^3 := dyad.trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.clog_le_of_le_pow d))
    omega
  by_cases large : Nat.sqrt (n-1)+1 ≤ s
  · rw [max_eq_left large] at small
    omega
  have r : 8 ≤ Nat.sqrt (n-1) := Nat.le_sqrt.mpr (by omega)
  have twice : p ≤ 2*Nat.sqrt (n-1) := by
    rw [max_eq_right (le_of_not_ge large)] at dyad
    have dpos : 1 < Nat.sqrt (n-1)+1 := by omega
    have lt := Nat.pow_pred_clog_lt_self 2 dpos
    rw [dyad, ← Nat.succ_pred_eq_of_pos (Nat.clog_pos Nat.one_lt_two dpos), pow_succ']
    omega
  have bound := Nat.mul_le_mul_right (Nat.sqrt (n-1)) r
  have := Nat.sqrt_le (n-1)
  omega

private theorem tight_div {n s p b : ℕ} (hs : 1 ≤ s) (root : 5 ≤ Nat.sqrt (n-1))
    (dyad : p = 2^Nat.clog 2 (max s (Nat.sqrt (n-1)+1))) (small : p < 2 * max s (Nat.sqrt (n-1)+1)) (fit : n ≤ p*(b+1)) :
    n/s ≤ 4*(b+1)*(b+1) := by
  by_cases high : Nat.sqrt (n-1)+1 ≤ s
  · rw [max_eq_left high] at small
    have cap : n/s ≤ 2*(b+1) := by
      apply Nat.le_of_mul_le_mul_right _ hs
      nlinarith only [Nat.div_mul_le_self n s, fit, Nat.mul_le_mul_right (b+1) small.le]
    nlinarith
  rw [max_eq_right (le_of_not_ge high)] at dyad
  have bound : p ≤ 2*Nat.sqrt (n-1) := by
    have dpos : 1 < Nat.sqrt (n-1)+1 := by omega
    have lt := Nat.pow_pred_clog_lt_self 2 dpos
    rw [dyad, ← Nat.succ_pred_eq_of_pos (Nat.clog_pos Nat.one_lt_two dpos), pow_succ']
    omega
  have pbound : p ≤ 4*(b+1) := by
    by_contra! large
    have back : 2*(b+1) ≤ Nat.sqrt (n-1) := by omega
    have sq : Nat.sqrt (n-1)*Nat.sqrt (n-1) < n := by
      have := Nat.sqrt_le (n-1)
      have := Nat.sqrt_le_self (n-1)
      omega
    nlinarith only [sq, fit, Nat.mul_le_mul_right (b+1) bound,
      Nat.mul_le_mul_left (Nat.sqrt (n-1)) back]
  exact (Nat.div_le_self n s).trans (fit.trans (Nat.mul_le_mul_right (b+1) pbound))

end RankSlope

open RankSlope

/-- The rounded logarithmic factor uses the fourth power of the number
of rows, with no loss from rounding log₂ b down to an integer. -/
theorem greedyRankSlopeTightParameters : GreedyRankSlopeTightParameters := by
  intro n k s hn hs sn sk cap
  by_cases first : n = 32
  · subst n
    refine ⟨8,4,?_,by decide,by decide,fourth_power hs sn (by decide) ?_⟩
    · refine ⟨(isPrimePow_nat_iff 8).mpr ⟨2,3,Nat.prime_two,by decide,rfl⟩,
        by decide, by decide, by omega, sk, by decide, Or.inr ?_⟩
      exact (Nat.add_le_add (Nat.mul_le_mul_right _ (show s ≤ 4 by omega))
        (show k-s ≤ 1024 by omega)).trans (by decide)
    · have := Nat.div_le_self 32 s
      omega
  have root : 5 ≤ Nat.sqrt (n-1) := Nat.le_sqrt.mpr (by omega)
  let d := max s (Nat.sqrt (n-1)+1)
  let p := 2^Nat.clog 2 d
  let b := (n-1)/p
  have dpos : 1 < d := by unfold d; omega
  have dp : d ≤ p := Nat.le_pow_clog Nat.one_lt_two d
  have pp : IsPrimePow p := (isPrimePow_nat_iff p).mpr
    ⟨2,_,Nat.prime_two,Nat.clog_pos Nat.one_lt_two dpos,rfl⟩
  have small : p < 2*d := dyadic_lt dpos
  have pos : 0 < p := by omega
  have four := tight_grid (by omega : 33 ≤ n) sn small rfl
  have hb : 4 ≤ b := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have grid : p*b ≤ n-1 := Nat.mul_div_le _ _
  have rootP := (le_max_right s (Nat.sqrt (n-1)+1)).trans dp
  have bp : b ≤ p := Nat.le_of_mul_le_mul_left (grid.trans
    ((Nat.lt_succ_sqrt (n-1)).le.trans (Nat.mul_le_mul rootP rootP))) pos
  have fit : n ≤ p*(b+1) := by
    rw [Nat.mul_succ]
    have rem := Nat.mod_add_div (n-1) p
    have lt := Nat.mod_lt (n-1) pos
    unfold b
    omega
  have fill : 4*n ≤ 5*(p*b) := by nlinarith only [fit,Nat.mul_le_mul_left p hb]
  exact ⟨p,b,room (by omega) pp (by omega) bp ((le_max_left _ _).trans dp) sk
    (by omega) cap,hb,fill,fourth_power hs sn hb (tight_div hs root rfl small fit)⟩

end RankingsWithoutFrequencies.Foundations.Choice
