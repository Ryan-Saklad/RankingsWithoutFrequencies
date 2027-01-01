module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapStatement
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # The division of t+2 private words between two populations -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- For separating binary tests, equality in the overlap bound at t+2
private words forces one side to contain exactly one of them. -/
def WeakPatternEndpointDivision (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w → ∀ t : ℕ, 1 ≤ t →
    ∀ A B : Finset X, SameWeakPatterns w t A B → (A ∆ B).card = t+2 →
      2*((A ∆ B).card*(t+1)+1) = 2*(A ∩ B).card + (A ∆ B).card*((A ∆ B).card+1) →
      (A \ B).card = 1 ∨ (B \ A).card = 1

/-- On at least t+3 names, any prescribed division of t+2 private
rankings is possible with binom(t+1,2)+1 common rankings. -/
def GreedyRankWeakExtra (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, t+3 ≤ Fintype.card V → ∀ a b : ℕ, a+b = t+2 →
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ (A ∩ B).card = (t+1).choose 2 + 1

end RankingsWithoutFrequencies.Foundations.Choice
