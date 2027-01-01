module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartialStatement
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # A common-part bound for a large symmetric difference -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- For m > t private words and m < 2^(t+1), the number of shared words
is at least the binomial coefficient (t+2−⌊log₂ m⌋ choose 2). -/
def WeakPatternMany (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), SameWeakPatterns w t A B →
      t < (A ∆ B).card → (A ∆ B).card < 2^(t+1) →
      Nat.choose (t+2-Nat.log 2 (A ∆ B).card) 2 ≤ (A ∩ B).card

end RankingsWithoutFrequencies.Foundations.Choice
