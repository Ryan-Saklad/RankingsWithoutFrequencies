module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeRegimeStatement
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Sqrt

/-! # Choosing a grid and reserving fixed rankings -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

namespace RankSlope

private theorem pred_factorial {n : ℕ} (hn : 1 ≤ n) :
    Nat.factorial n = n * Nat.factorial (n-1) := by
  conv => lhs; rw [← Nat.sub_add_cancel hn,Nat.factorial_succ]
  rw [Nat.sub_add_cancel hn]

private theorem square_room {n : ℕ} (hn : 6 ≤ n) : n*n ≤ Nat.factorial (n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.succ_sub_one]
    rw [pred_factorial (by omega : 1 ≤ n)]
    apply le_trans _ (Nat.mul_le_mul_left n ih)
    nlinarith [Nat.mul_le_mul_right (n*n) hn]

/-- One spare name gives room for the padded regime through n². -/
theorem room {n p b s k : ℕ} (hn : 6 ≤ n) (pp : IsPrimePow p)
    (hb : 2 ≤ b) (bp : b ≤ p) (sp : s ≤ p) (sk : s ≤ k) (grid : p*b < n)
    (cap : k ≤ n*n) : RankSlopeRoom n p b s k := by
  refine ⟨pp,hb,bp,sp,sk,grid.le,Or.inr ?_⟩
  have bound : Nat.factorial b ^ p ≤ Nat.factorial (n-1) := by
    have dvd : Nat.factorial b ^ p ∣ Nat.factorial (p*b) := by
      simpa using Nat.prod_factorial_dvd_factorial_sum (range p) (fun _ => b)
    exact (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le (by omega))
  have small : s + 1 ≤ n := by nlinarith
  calc
    _ ≤ s * Nat.factorial (n-1) + Nat.factorial (n-1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ bound)
        ((Nat.sub_le k s).trans (cap.trans (square_room hn)))
    _ = (s+1)*Nat.factorial (n-1) := (Nat.succ_mul _ _).symm
    _ ≤ n*Nat.factorial (n-1) := Nat.mul_le_mul_right _ small
    _ = Nat.factorial n := (pred_factorial (by omega)).symm

private theorem log_comparison {b s n : ℕ} (hb : 2 ≤ b) (hs : 1 ≤ s)
    (fit : n ≤ 15*b*b*s) : Nat.clog 2 (1+n/s) ≤ 8*Nat.log 2 b := by
  have div : n/s ≤ 15*b*b :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self n s).trans fit) hs
  let l := Nat.log 2 b
  have pos : 1 ≤ l := Nat.le_log_of_pow_le (by decide) (by simpa using hb)
  apply Nat.clog_le_of_le_pow
  calc
    1+n/s ≤ 16*(b*b) := by nlinarith
    _ ≤ 2^4 * (2^(l+1) * 2^(l+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le)
    _ ≤ 2^(8*l) := by rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem size_bound {b s n p : ℕ} (hb : 2 ≤ b) (hs : 1 ≤ s)
    (large : 2*n ≤ 3*(p*b)) (small : p < 2 * max s (Nat.sqrt n+1))
    (root : 5 ≤ Nat.sqrt n) : n ≤ 15*b*b*s := by
  by_cases hit : Nat.sqrt n+1 ≤ s
  · rw [max_eq_left hit] at small
    have h : n ≤ 3*b*s := by nlinarith [Nat.mul_le_mul_right b small.le]
    exact h.trans (by rw [mul_assoc 15]; gcongr <;> nlinarith)
  · rw [max_eq_right (by omega : s ≤ Nat.sqrt n+1)] at small
    let r := Nat.sqrt n
    have rel : 2*(r*r) ≤ 3*((3*r)*b) :=
      (Nat.mul_le_mul_left 2 (Nat.sqrt_le n)).trans
        (large.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right b (by unfold r; omega))))
    have h : 2*r ≤ 9*b := Nat.le_of_mul_le_mul_right
      (show (2*r)*r ≤ 9*b*r by nlinarith only [rel]) (by unfold r; omega)
    have pb : p ≤ 10*b := by unfold r at h; omega
    have ans : n ≤ 15*b*b := by nlinarith only [large,Nat.mul_le_mul_right b pb]
    exact ans.trans (Nat.le_mul_of_pos_right _ hs)

end RankSlope

open RankSlope

/-- Take the next power of two above both the number of slopes and the
square root of the label count, then fill whole rows with those field sizes. -/
theorem greedyRankSlopeParameters : GreedyRankSlopeParameters := by
  intro n k s hn hs sn sk cap
  let d := max s (Nat.sqrt n+1)
  let p := 2 ^ Nat.clog 2 d
  let b := (n-1)/p
  have root : 5 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have dpos : 1 < d := by unfold d; omega
  have dp : d ≤ p := Nat.le_pow_clog (by decide) d
  have pp : IsPrimePow p := (isPrimePow_nat_iff p).mpr
    ⟨2,_,Nat.prime_two,Nat.clog_pos (by decide) dpos,rfl⟩
  have small : p < 2*d := by
    have h := Nat.pow_pred_clog_lt_self 2 dpos
    conv => lhs; unfold p; rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos Nat.one_lt_two dpos),pow_succ']
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  have fit : 2*p < n := by
    have h : 4*(Nat.sqrt n+1) ≤ n := by
      nlinarith [Nat.sqrt_le n]
    unfold d at small
    omega
  have pos : 0 < p := by omega
  have hb : 2 ≤ b := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have prod : p*b ≤ n-1 := Nat.mul_div_le (n-1) p
  have rootP : Nat.sqrt n + 1 ≤ p := (le_max_right _ _).trans dp
  have bp : b ≤ p := Nat.le_of_mul_le_mul_left
    (prod.trans ((Nat.sub_le n 1).trans ((Nat.lt_succ_sqrt n).le.trans
      (Nat.mul_le_mul rootP rootP)))) pos
  have big : n ≤ p*(b+1) := by
    have r := Nat.mod_add_div (n-1) p
    have m := Nat.mod_lt (n-1) pos
    rw [Nat.mul_succ]
    unfold b
    omega
  have large : 2*n ≤ 3*(p*b) := by nlinarith [Nat.mul_le_mul_left p hb]
  exact ⟨p,b,room (by omega) pp hb bp ((le_max_left _ _).trans dp) sk (by omega) cap,
    large,log_comparison hb hs (size_bound hb hs large small root)⟩

end RankingsWithoutFrequencies.Foundations.Choice
