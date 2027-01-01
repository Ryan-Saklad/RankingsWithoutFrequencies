module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartialStatement

@[expose] public section

/-! # The increasing branch of the partial recovery bound -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- Widths and positive support sizes in the exact error formula. -/
def WeakPatternErrorRange (t k : ℕ) : Prop :=
  1 ≤ k ∧ ((4 ≤ t ∧ k ≤ (t+1)*(t+1)/2 + 1) ∨ (t = 3 ∧ k ≤ 7))

/-- The integer r lies on the increasing branch of the quadratic
2r(t-r+1)+1 and its value is at most k. -/
def WeakPatternLossCandidate (t k r : ℕ) : Prop :=
  2*r ≤ t+1 ∧ 2*r*(t+1)+1 ≤ k + 2*r*r

/-- In the exact error range the loss of every consistent estimate is a
candidate. Through size 4t−4 at t ≥ 4, or size seven at t = 3, there is at
most one replacement. -/
def WeakPatternBoundary (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), SameWeakPatterns w t A B →
      A.card = B.card → WeakPatternErrorRange t A.card →
      WeakPatternLossCandidate t A.card (A \ B).card ∧
        (A.card + 4 ≤ 4*t → (A \ B).card ≤ 1)

end RankingsWithoutFrequencies.Foundations.Choice
