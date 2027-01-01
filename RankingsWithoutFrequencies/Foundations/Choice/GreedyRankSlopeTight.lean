module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeTightParameters
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The ten-factor slope bound for weak comparison recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

namespace RankSlope

/-- The geometric mean of a block of consecutive natural numbers is
at least the geometric mean of the endpoints, in squared product form. -/
theorem ascFactorial_pair (a b : ℕ) :
    (a*(a+(b-1)))^b ≤ (a.ascFactorial b)^2 := by
  calc
    _ = ∏ _i ∈ range b, a*(a+(b-1)) := by simp
    _ ≤ ∏ i ∈ range b, (a+i)*(a+(b-1-i)) := by
      apply prod_le_prod
      intro i hi
      have less := mem_range.mp hi
      have sum : b-1-i+i = b-1 := by omega
      nlinarith only [congrArg (fun x => a*x) sum, Nat.zero_le (i*(b-1-i))]
    _ = _ := by
      rw [prod_mul_distrib,prod_range_reflect (fun i => a+i),
        Nat.ascFactorial_eq_prod_range,pow_two]

theorem factorial_pair (b : ℕ) : b^b ≤ (Nat.factorial b)^2 := by
  by_cases pos : 1 ≤ b
  · have h := ascFactorial_pair 1 b
    rw [one_mul, Nat.add_sub_of_le pos, Nat.one_ascFactorial] at h
    exact h
  · obtain rfl : b = 0 := by omega
    decide

/-- The slope family has enough members both for the logarithmic
bound and for a uniform lower bound linear in sn. -/
theorem tight_entropy {b p s n l : ℕ} (hb : 4 ≤ b)
    (fill : 4*n ≤ 5*(p*b)) (log : 2^l ≤ b^4) :
    2^(s*n*l) ≤ ((Nat.factorial b)^(p*s))^10 ∧
    2^(4*s*n) ≤ ((Nat.factorial b)^(p*s))^5 := by
  have two : 2^b ≤ Nat.factorial b := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ (0 : ℕ))).mp
    rw [← pow_mul, mul_comm b 2, pow_mul]
    exact (Nat.pow_le_pow_left hb b).trans (factorial_pair b)
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ (0 : ℕ))).mp
    calc
      _ = (2^l)^(s*(4*n)) := by rw [← pow_mul,← pow_mul]; congr 1; ring
      _ ≤ (b^4)^(s*(4*n)) := Nat.pow_le_pow_left log _
      _ ≤ (b^4)^(s*(5*(p*b))) :=
        Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ fill)
      _ = (b^b)^(20*(p*s)) := by rw [← pow_mul,← pow_mul]; congr 1; ring
      _ ≤ ((Nat.factorial b)^2)^(20*(p*s)) := Nat.pow_le_pow_left (factorial_pair b) _
      _ = _ := by simp only [← pow_mul]; congr 1; ring
  · calc
      _ ≤ 2^(b*(5*(p*s))) := Nat.pow_le_pow_right Nat.zero_lt_two
        (by nlinarith only [Nat.mul_le_mul_left s fill])
      _ = (2^b)^(5*(p*s)) := pow_mul _ _ _
      _ ≤ (Nat.factorial b)^(5*(p*s)) := Nat.pow_le_pow_left two _
      _ = _ := by rw [← pow_mul, mul_comm 5]

end RankSlope

/-- Every deterministic strategy recovering all size-k populations needs
at least snΛ/10 comparison slots, even when queries are chosen adaptively. -/
theorem greedyRankSlopeTight {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankSlopeTight V := by
  intro k s t q hn hs sn sk cap W all plan
  obtain ⟨p,b,room,hb,fill,logs⟩ :=
    greedyRankSlopeTightParameters (Fintype.card V) k s hn hs sn sk cap
  have count := greedyRankSlope p b s k t q room W all plan
  obtain ⟨a,c⟩ := RankSlope.tight_entropy (s := s) hb fill logs
  have one := a.trans (Nat.pow_le_pow_left count 10)
  have two := c.trans (Nat.pow_le_pow_left count 5)
  rw [← pow_mul, mul_comm (q*t) 10] at one
  rw [← pow_mul, mul_comm (q*t) 5] at two
  exact ⟨(Nat.pow_le_pow_iff_right Nat.one_lt_two).mp one,
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp two⟩

end RankingsWithoutFrequencies.Foundations.Choice
