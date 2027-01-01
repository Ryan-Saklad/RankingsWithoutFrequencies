module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # Recovering an unknown number of rankings by insertion -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch RankingsWithoutFrequencies.Foundations.Sequence

/-- A single strategy recovers every nonempty population without knowing its size.
It asks only comparisons between distinct names, at width at most n−1.
On an actual population of size k its cost is at most k (binom(n+1,2)−1)
whole queries. -/
def GreedyRankWeakInsertion (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∃ T : QueryTree (Finset (V × V)) (Set (V × V → Bool)) (Finset (Equiv.Perm V)),
    (∀ r, ∀ S ∈ T.queries r, S.card ≤ n-1 ∧ ∀ p ∈ S, p.1 ≠ p.2) ∧
    ∀ A : Finset (Equiv.Perm V), A.Nonempty →
      T.run (reply rankComparisonBit A) = A ∧
      T.depth (reply rankComparisonBit A) ≤ A.card * ((n+1).choose 2-1)

end RankingsWithoutFrequencies.Foundations.Choice
