module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

/-! # Support sizes at a prescribed overlap under weak observations -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- For incomparable supports the 2t+1 bound applies separately on each side.
A side with two private words has at least 3t members when t ≥ 4. -/
def WeakPatternIncomparable (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), SameWeakPatterns w t A B →
      (¬ A ⊆ B) → (¬ B ⊆ A) → 3 ≤ t →
        2*t+1 ≤ A.card ∧ (1 < (A \ B).card → 4 ≤ t → 3*t ≤ A.card)

/-- Two supports of the same size k differing by replacing r ≥ 1 words can agree
through t tests only if k + 2r² ≥ 2r(t+1)+1. -/
def WeakPatternOverlap (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t r : ℕ) (A B : Finset X), A.card = B.card → A ≠ B →
      (A \ B).card = r → SameWeakPatterns w t A B →
        2*r*(t+1)+1 ≤ A.card + 2*r*r

end RankingsWithoutFrequencies.Foundations.Choice
