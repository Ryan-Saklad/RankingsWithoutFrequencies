module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakDivisionStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakBoundary
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExtra
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Equality and attainment with t+2 private words -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- At the endpoint of the overlap bound, equality forces a split
of one against t+1 for any separating family of binary tests. -/
theorem weakPatternEndpointDivision {X I : Type*} [DecidableEq X] :
    WeakPatternEndpointDivision X I := by
  intro w sep t ht A B h size tight
  exact h.endpoint_division sep ht size tight

/-- A fresh coordinate permits every split, including nested populations. -/
theorem greedyRankWeakExtra {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakExtra V := by
  intro t room a b split
  obtain ⟨Z,U,z,u,away,h⟩ := weakHiddenRankTwoExtra t room
  obtain ⟨A,B,same,left,right,common⟩ := SameWeakPatterns.hidden_partition h away
    (show a+b ≤ U.card by omega)
  exact ⟨A,B,same,left,right,by rw [common,z]⟩

open Finset
open scoped symmDiff

/-- The least common part for a prescribed split of t+2 private rankings.
A singleton side needs binom(t+1,2) common rankings. Every other split
needs exactly one more. -/
theorem greedyRankWeakDivisionMinimum {V : Type*} [Fintype V] [LinearOrder V]
    {t a b : ℕ} (ht : 1 ≤ t) (split : a+b = t+2)
    (room : t+2+(if a = 1 ∨ b = 1 then 0 else 1) ≤ Fintype.card V) :
    IsLeast {r : ℕ | ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ (A ∩ B).card = r}
      ((t+1).choose 2 + if a = 1 ∨ b = 1 then 0 else 1) := by
  have choose2 := Nat.two_mul_choose_two (t+1)
  rw [Nat.add_sub_cancel] at choose2
  constructor
  · by_cases one : a = 1 ∨ b = 1
    · rw [ite_eq_left one, add_zero]
      obtain ⟨A,B,h,l,r,c⟩ := (greedyRankWeakHidden t
        (show t+2 ≤ Fintype.card V by omega)).1 (t+1) 1 (by omega) (Or.inr ⟨rfl,rfl⟩)
      have common : (A ∩ B).card = (t+1).choose 2 := by nlinarith only [c,choose2]
      rcases one with ha | hb
      · exact ⟨B,A,SameWeakPatterns.symm h,by omega,by omega,by rw [inter_comm,common]⟩
      exact ⟨A,B,h,by omega,by omega,common⟩
    rw [ite_eq_right one] at room ⊢
    exact greedyRankWeakExtra t room a b split
  · rintro r ⟨A,B,h,l,r',rfl⟩
    have size : (A ∆ B).card = t+2 := by rw [SameWeakPatterns.private_card,l,r',split]
    have ne : A ≠ B := symmDiff_nonempty.mp (card_pos.mp (by omega))
    have base := SameWeakPatterns.overlap h rankComparisonBit_injective ne
    rw [size] at base
    have lo : (t+1).choose 2 ≤ (A ∩ B).card := by nlinarith only [base,choose2]
    by_cases one : a = 1 ∨ b = 1
    · simpa [one] using lo
    rw [ite_eq_right one]
    by_contra! small
    apply one
    rw [← l, ← r']
    apply SameWeakPatterns.endpoint_division h rankComparisonBit_injective ht size
    rw [size]
    nlinarith only [choose2,show (A ∩ B).card = (t+1).choose 2 by omega]

end RankingsWithoutFrequencies.Foundations.Choice
