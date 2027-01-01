module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlaneStatement
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! # The square-root width obstruction at prescribed support size -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- At every size k ≥ 160 on at least k/2 names, width at most
t = ⌊√(2k/5)⌋ forces worst-case loss at least ⌊t²/2⌋.
In particular the loss is at least k/5−t−1. -/
def GreedyRankWeakPlaneScale (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ k v q d : ℕ, 160 ≤ k → k ≤ 2 * Fintype.card V →
    let t := Nat.sqrt (2*k/5)
    v ≤ t → Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) v q →
      t*t/2 ≤ d ∧ k ≤ 5*(d+t+1)

end RankingsWithoutFrequencies.Foundations.Choice
