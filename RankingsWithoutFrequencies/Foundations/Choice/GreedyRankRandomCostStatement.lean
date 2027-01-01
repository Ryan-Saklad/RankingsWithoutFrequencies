module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRecoveryStatement
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-! # Worst-case budgets for randomized weak recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Sequence MeasureTheory WeakBatch WeakJoin
open scoped ENNReal

/-- A random seed selects a deterministic query tree. On each admissible
population the success event is measurable and has probability at least
two thirds. Every seed respects both budgets on that population. -/
def WeakBatch.RandomRecovery {X I S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (w : X → I → Bool) (W : Set (Finset X)) (t q : ℕ) : Prop :=
  ∃ T : S → QueryTree (Finset I) (Set (I → Bool)) (Finset X),
    ∀ A ∈ W, (∀ s, (T s).depth (reply w A) ≤ q ∧
      ∀ J ∈ (T s).queries (reply w A), J.card ≤ t) ∧
      MeasurableSet {s | (T s).run (reply w A) = A} ∧
      2 ≤ 3 * μ {s | (T s).run (reply w A) = A}

/-- Randomization with success at least two thirds requires qt ≥ snΛ/12
whenever the class contains every size-k population in the slope regime. -/
def GreedyRankRandomSlope (V S : Type*) [Fintype V] [LinearOrder V]
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] : Prop :=
  let n := Fintype.card V
  ∀ k s t q : ℕ, 32 ≤ n → 1 ≤ s → 8*s ≤ n → s ≤ k → k ≤ n*n →
    ∀ W : Set (Finset (Equiv.Perm V)), (∀ A, A.card = k → A ∈ W) →
      RandomRecovery μ rankComparisonBit W t q →
        s*n*Nat.clog 2 (1+n/s) ≤ 12*(q*t)

/-- For either known size or a size cap, n ≥ 32 and t ≤ k, a randomized
strategy with at least two-thirds success on every population requires
at least B/30 queries. -/
def GreedyRankRandomCost (V S : Type*) [Fintype V] [LinearOrder V]
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] : Prop :=
  let n := Fintype.card V
  ∀ k t q : ℕ, 32 ≤ n → 1 ≤ k → t ≤ k →
    ((k < Nat.factorial n ∧ RandomRecovery μ (rankComparisonBit (V := V))
        {A | A.card = k} t q) ∨
     RandomRecovery μ (rankComparisonBit (V := V)) {A | A.Nonempty ∧ A.card ≤ k} t q) →
      recoveryScale n k ≤ 30*q

end RankingsWithoutFrequencies.Foundations.Choice
