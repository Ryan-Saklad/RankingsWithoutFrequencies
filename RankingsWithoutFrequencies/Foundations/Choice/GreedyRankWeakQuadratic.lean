module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakQuadraticStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMany
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlane
public import Mathlib.Tactic.IntervalCases

/-! # Explicit quadratic bounds for the minimum overlap -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

private theorem odd_square_lt_pow {i : ℕ} (hi : 8 ≤ i) :
    (2*i+1)*(2*i+1) < 2^(i+1) := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right i hi]

private theorem depth_choice {t : ℕ} (ht : 2 ≤ t) :
    ∃ d l : ℕ, d+l = t ∧ t*t < 2^(l+1) ∧ t*t ≤ 8*((d+2)*(d+1)) := by
  by_cases h : t < 16
  · refine ⟨t - Nat.log 2 (t*t), Nat.log 2 (t*t), ?_⟩
    interval_cases t <;> decide
  refine ⟨t - t/2, t/2, by omega, ?_, ?_⟩
  · exact (Nat.mul_self_le_mul_self (show t ≤ 2*(t/2)+1 by omega)).trans_lt
      (odd_square_lt_pow (by omega))
  · have h₀ : t ≤ 2*(t - t/2) := by omega
    nlinarith only [Nat.mul_self_le_mul_self h₀, Nat.zero_le (t - t/2)]

/-- The quadratic lower bound holds for any separating binary tests,
independently of the number of available tests. -/
theorem SameWeakPatterns.quadratic {X I : Type*} [DecidableEq X] {w : X → I → Bool}
    {t : ℕ} {A B : Finset X} (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 2 ≤ t) (hm : t < (A ∆ B).card) (hm' : (A ∆ B).card ≤ t*t) :
    t*t ≤ 16*(A ∩ B).card := by
  obtain ⟨d, l, he, hp, hb⟩ := depth_choice ht
  have := h.common_of_private_lt_pow sep d l he hm (hm'.trans_lt hp)
  omega

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- One affine-plane family realizes every prescribed split of at most
`t²` private rankings with a common part of size strictly below `2t²`. -/
theorem weakRankPlaneSplit {t a b : ℕ} (ht : 2 ≤ t) (room : t*t + 2*t ≤ Fintype.card V)
    (hm : a+b ≤ t*t) :
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ (A ∩ B).card < 2*t*t := by
  obtain ⟨q, Z, U, _, high, size, cap, away, h⟩ := weakHiddenRankPlane t ht room
  obtain ⟨A, B, he, ha, hb, hc⟩ := SameWeakPatterns.hidden_partition h away (hm.trans cap)
  refine ⟨A, B, he, ha, hb, ?_⟩
  rw [hc, size]
  nlinarith only [Nat.mul_le_mul_left t (show q+1 ≤ 2*t from high), ht]

/-- The least overlap over all rankings with exactly `m` private members lies
between `t²/16` and `2t²`, uniformly for `t < m ≤ t²`. -/
theorem greedyRankWeakQuadratic : GreedyRankWeakQuadratic V := by
  intro t m ht hlo hhi room
  let C := {j | ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A ∆ B).card = m ∧ (A ∩ B).card = j}
  obtain ⟨A, B, same, ha, hb, hc⟩ := weakRankPlaneSplit (a := m) (b := 0) ht room (by omega)
  have mem : (A ∩ B).card ∈ C := ⟨A, B, same, by
    rw [SameWeakPatterns.private_card, ha, hb, add_zero], rfl⟩
  have low (c : ℕ) (h : c ∈ C) : t*t ≤ 16*c := by
    obtain ⟨P, Q, hs, hm, rfl⟩ := h
    exact SameWeakPatterns.quadratic hs rankComparisonBit_injective ht
      (by rwa [hm]) (by rwa [hm])
  have hmin := Nat.sInf_mem (s := C) ⟨_, mem⟩
  exact ⟨⟨sInf C, ⟨hmin, fun _ h => Nat.sInf_le h⟩, low _ hmin,
    (Nat.sInf_le mem).trans_lt hc⟩, fun a b he => weakRankPlaneSplit ht room (he.trans_le hhi)⟩

end RankingsWithoutFrequencies.Foundations.Choice
