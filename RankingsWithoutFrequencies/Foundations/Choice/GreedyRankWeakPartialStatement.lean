module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapStatement

@[expose] public section

/-! # Partial recovery of supports from frequency-free binary patterns -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- Beyond t+2 private objects, the quadratic lower bound on the common
part of two indistinguishable supports is strict. -/
def WeakPatternStrictOverlap (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), SameWeakPatterns w t A B →
      t + 3 ≤ (A ∆ B).card →
      2 * ((A ∆ B).card * (t+1) + 1) <
        2 * (A ∩ B).card + (A ∆ B).card * ((A ∆ B).card + 1)

/-- If at least t words are private to one side or the other, the total
size is at least t² + 2t. At equal positive sizes k ≤ t²/4, every consistent
estimate of size k misses strictly fewer than k/t objects. -/
def WeakPatternPartial (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), SameWeakPatterns w t A B → 2 ≤ t →
      (t ≤ (A ∆ B).card → t*t + 2*t ≤ A.card + B.card) ∧
      (A.card = B.card → 0 < A.card → 4*A.card ≤ t*t →
        (A \ B).card * t < A.card)

end RankingsWithoutFrequencies.Foundations.Choice
