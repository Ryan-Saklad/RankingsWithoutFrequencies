module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapStatement
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # The least overlap with t+3 private words -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- At width t ≥ 3, two supports with t+3 private words in total share
at least binom(t+1,2) + ceil((t−1)/3) words, for any separating binary tests. -/
def WeakPatternOverlapThree (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w → ∀ (t : ℕ), 3 ≤ t →
    ∀ A B : Finset X, SameWeakPatterns w t A B → (A ∆ B).card = t+3 →
      (t+1).choose 2 + ((t-1) ⌈/⌉ 3) ≤ (A ∩ B).card

/-- For rankings on at least t+3 names, the bound on overlap at t+3
private words is attained. The two populations can have t+2 and one
private rankings respectively. -/
def GreedyRankWeakOverlapThree (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (t : ℕ), 3 ≤ t → t+3 ≤ Fintype.card V →
    let c := (t+1).choose 2 + ((t-1) ⌈/⌉ 3)
    (∀ A B : Finset (Equiv.Perm V), SameRankPatterns t A B →
      (A ∆ B).card = t+3 → c ≤ (A ∩ B).card) ∧
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A \ B).card = t+2 ∧ (B \ A).card = 1 ∧ (A ∩ B).card = c

end RankingsWithoutFrequencies.Foundations.Choice
