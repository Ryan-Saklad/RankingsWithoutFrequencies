module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlope
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeRegimeParameters
import Mathlib.Algebra.BigOperators.Intervals

/-! # Sparse and padded comparison lower bounds with explicit constants -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace RankSlope

/-- Pair the entries of b! with the same entries in reverse order. -/
private theorem paired (b : ℕ) : b^b ≤ Nat.factorial b ^ 2 := by
  calc
    _ = ∏ _i ∈ range b, b := by simp
    _ ≤ ∏ i ∈ range b, (i+1) * (b-1-i+1) := by
      apply prod_le_prod
      intro i hi
      have small := mem_range.mp hi
      have eq : b = (b-1-i) + i + 1 := by omega
      nlinarith [Nat.zero_le (i * (b-1-i))]
    _ = _ := by
      rw [prod_mul_distrib,prod_range_reflect (fun i => i+1),Finset.prod_range_add_one_eq_factorial,
        pow_two]

private theorem extract {b p s u : ℕ} (hb : 2 ≤ b) (count : Nat.factorial b ^ (p*s) ≤ 2^u) :
    Nat.log 2 b * b * (p*s) ≤ 2*u := by
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  calc
    _ = ((2^(Nat.log 2 b))^b)^(p*s) := by rw [← pow_mul,← pow_mul,Nat.mul_assoc]
    _ ≤ (b^b)^(p*s) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _) _
    _ ≤ (Nat.factorial b ^ 2)^(p*s) := Nat.pow_le_pow_left (paired b) _
    _ = (Nat.factorial b ^ (p*s))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2]
    _ ≤ (2^u)^2 := Nat.pow_le_pow_left count _
    _ = _ := by rw [← pow_mul,Nat.mul_comm u]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- At least one question is necessary when the fixed class contains
more than one possible population. -/
theorem positive {k t q : ℕ} (hk : 1 ≤ k) (room : k < Nat.factorial (Fintype.card V))
    (plan : Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A out => out = A) t q) : 1 ≤ q := by
  have count : k < (univ : Finset (Equiv.Perm V)).card := by
    rwa [card_univ,Fintype.card_perm]
  obtain ⟨A,_,size⟩ := exists_subset_card_eq count.le
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card (size ▸ count : A.card < univ.card)
  let B := insert y (A.erase x)
  have sizeB : B.card = k := by
    unfold B
    rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),card_erase_of_mem hx]
    omega
  obtain ⟨T,path,exactRun⟩ := plan
  by_contra! zero
  have budget := (path (reply rankComparisonBit A)).1
  rw [QueryTree.depth] at budget
  have none := List.length_eq_zero_iff.mp (show (T.queries (reply rankComparisonBit A)).length = 0
    by omega)
  have equal := T.run_congr (reply rankComparisonBit A) (reply rankComparisonBit B)
    (by simp [none])
  have eq : A = B := (exactRun A size).symm.trans (equal.trans (exactRun B sizeB))
  exact hy (eq.symm ▸ (show y ∈ B from mem_insert_self _ _))

end RankSlope

open RankSlope

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The integer entropy bound with an arbitrary number of active slopes. -/
theorem greedyRankSlopeRegime : GreedyRankSlopeRegime V := by
  intro k s t q hn hs sn sk cap plan
  set n := Fintype.card V
  obtain ⟨p,b,room,grid,logs⟩ := greedyRankSlopeParameters n k s hn hs sn sk cap
  have count := greedyRankSlope p b s k t q room {A : Finset (Equiv.Perm V) | A.card = k}
    (fun _ h => h) plan
  have bits := extract room.2.1 count
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = s * (2*n) * Nat.clog 2 (1+n/s) := by ring
    _ ≤ s * (3*(p*b)) * (8 * Nat.log 2 b) := Nat.mul_le_mul (Nat.mul_le_mul_left _ grid) logs
    _ = 24 * (Nat.log 2 b * b * (p*s)) := by ring
    _ ≤ 24 * (2*(q*t)) := Nat.mul_le_mul_left _ bits
    _ = _ := by ring

/-- Both uniform widths require the same asymptotic number of weak queries.
The bound includes the dense regime where one query is the only conclusion. -/
theorem greedyRankSlopeWidths : GreedyRankSlopeWidths V := by
  intro k q hn hk plan
  set n := Fintype.card V
  have atKnown (t : ℕ) (ht : t ≤ k)
      (fixed : Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A out => out = A) t q)
      (pos : 1 ≤ q) : (8*k ≤ n → n*Nat.clog 2 (1+n/k) ≤ 24*q) ∧
        (n < 8*k → n*n ≤ 60*(q*k)) := by
    have reduce (s : ℕ) (hs : 1 ≤ s) (sn : 8*s ≤ n) (sk : s ≤ k) (cap : k ≤ n*n) :
        s*n*Nat.clog 2 (1+n/s) ≤ 24*(q*k) :=
      (greedyRankSlopeRegime k s t q hn hs sn sk cap fixed).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
    constructor
    · intro small
      apply Nat.le_of_mul_le_mul_left _ hk
      have h := reduce k hk small le_rfl (by nlinarith)
      nlinarith only [h]
    · intro dense
      by_cases cap : k ≤ n*n
      · let s := n/8
        have hs : 1 ≤ s := by unfold s; omega
        have sn : 8*s ≤ n := by unfold s; omega
        have h := reduce s hs sn (by unfold s; omega) cap
        have log : 4 ≤ Nat.clog 2 (1+n/s) := by
          have eight := (Nat.le_div_iff_mul_le hs).mpr sn
          exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
            (show 2^3 < 1+n/s by omega)
        have aux : n ≤ 10*s := by unfold s; omega
        nlinarith only [h,Nat.mul_le_mul_left (s*n) log,Nat.mul_le_mul_right n aux]
      · nlinarith [Nat.mul_le_mul_right k pos]
  rcases plan with ⟨room,known⟩|cap
  · have pos := positive hk room known
    exact ⟨pos,atKnown _ (by unfold knownWidth; split <;> omega) known pos⟩
  · obtain ⟨T,path,success⟩ := cap
    have fixed (j : ℕ) (hj : j ≤ k) :
        Solves (rankComparisonBit (V := V)) {A | A.card = j}
          (fun A out => out = A) (capWidth k) q :=
      ⟨T,path,fun A ha => success A ((show A.card = j from ha).le.trans hj)⟩
    have room : 1 < Nat.factorial n :=
      lt_of_lt_of_le (show 1 < Nat.factorial 2 by decide) (Nat.factorial_le (by omega))
    have pos := positive le_rfl room (fixed 1 hk)
    exact ⟨pos,atKnown _ (by unfold capWidth; split <;> omega) (fixed k le_rfl) pos⟩

end RankingsWithoutFrequencies.Foundations.Choice
