module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimaxStatement
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-! # The longer range of the exact loss formula at odd widths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- At odd width t ≥ 5, up to size (t+1)²/2 + ceil((t−1)/3), two supports
of equal positive size with the same replies to separating binary tests
differ by at most the quadratic radius. At size at most 4t−4 this permits
at most one replacement. -/
def WeakPatternOddBoundary (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), 5 ≤ t → Odd t → SameWeakPatterns w t A B →
      A.card = B.card → 1 ≤ A.card → A.card ≤ (t+1)^2 / 2 + ((t-1) ⌈/⌉ 3) →
      (A \ B).card ≤ weakPatternRadius t A.card ∧
        (A.card + 4 ≤ 4*t → (A \ B).card ≤ 1)

/-- On at least t+2 names, at odd width t ≥ 5, the minimum worst-case
number of missed rankings is the quadratic radius through size
(t+1)²/2 + ceil((t−1)/3). The output can be any estimate of size k. -/
def GreedyRankWeakOddMinimax (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t k d : ℕ, 5 ≤ t → Odd t → t+2 ≤ Fintype.card V →
    1 ≤ k → k ≤ (t+1)^2 / 2 + ((t-1) ⌈/⌉ 3) →
    ((∃ q, Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q) ↔
      weakPatternRadius t k ≤ d)

end RankingsWithoutFrequencies.Foundations.Choice
