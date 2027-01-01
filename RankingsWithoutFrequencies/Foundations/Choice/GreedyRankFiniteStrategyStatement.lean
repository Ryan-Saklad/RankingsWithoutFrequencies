module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthStatement

@[expose] public section

/-! # Feasibility of exact and approximate answers from weak comparisons -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakJoin WeakBatch

/-- With finitely many binary tests and a nonempty output space, a
deterministic strategy with finite worst-case query count exists exactly
when each class of populations having identical replies has a common
valid output. There is no injectivity condition on the tests. -/
def WeakPatternConsistency (X I O : Type*) [Finite I] [Nonempty O] : Prop :=
  ∀ (w : X → I → Bool) (W : Set (Finset X)) (good : Finset X → O → Prop) (t : ℕ),
    (∃ q, Solves w W good t q) ↔
      ∀ A ∈ W, ∃ o, ∀ B ∈ W, SameWeakPatterns w t A B → good B o

/-- Finite deterministic exact recovery at any width t, for known size
or a cap on the size of a nonempty ranking population. -/
def GreedyRankFiniteStrategy (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k t : ℕ, 2 ≤ n → 1 ≤ k →
    (k < Nat.factorial n →
      ((∃ q, Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A o => o = A) t q) ↔
        min (knownWidth k) (n-1) ≤ t)) ∧
    ((∃ q, Solves (rankComparisonBit (V := V)) {A | A.Nonempty ∧ A.card ≤ k}
        (fun A o => o = A) t q) ↔ min (capWidth k) (n-1) ≤ t)

end RankingsWithoutFrequencies.Foundations.Choice
