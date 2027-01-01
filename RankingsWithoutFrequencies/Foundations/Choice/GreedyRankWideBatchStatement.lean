module

public import Mathlib.Algebra.Order.Floor.Div
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSortStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapsStatement

@[expose] public section

/-! # Population recovery via simultaneous sorting of short gaps -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

namespace WeakJoin

/-- Only sets of at least two and fewer than 2b³ names need an
individual sorting procedure. The budget per round is y per name. -/
def SmallGapSort (V : Type*) [LinearOrder V] (b y d : ℕ) : Prop :=
  ∀ U : Finset V, 2 ≤ U.card → U.card < 2*b^3 →
    ∃ T : QueryTree (Finset (V × V)) (V × V → Bool) (V × V → Bool),
      ∀ r : Equiv.Perm V,
        let o := parallelBits (rankComparisonBit r)
        T.depth o ≤ d ∧ (∀ S ∈ T.queries o, S.card ≤ U.card*y) ∧
        ∀ p ∈ U ×ˢ U, T.run o p = rankComparisonBit r p

/-- The first term pays for the initial lists, all pivot comparisons,
and all ordered pairs inside the large gaps. The second term pays for
d rounds of the simultaneous sorting procedures. -/
def wideBatchBudget (n k t y d : ℕ) : ℕ :=
  1913 * (67 * (k*n ⌈/⌉ t) + (k*(n*y) ⌈/⌉ t)*d)

end WeakJoin

open WeakJoin

/-- Any sorting bound for small gaps gives a finite adaptive strategy
for nonempty populations of at most k rankings, for k ≤ n and t ≥ k.
The parameter b is any upper bound on the number of initial lists,
subject to b ≥ 40. -/
def GreedyRankWideBatch (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k b t y d : ℕ, 0 < k → k ≤ n → 40 ≤ b → n ≤ b*k → k ≤ t →
    SmallGapSort V b y d →
    Solves (rankComparisonBit (V := V)) {A | A.Nonempty ∧ A.card ≤ k}
      (fun A out => out = A) t (wideBatchBudget n k t y d)

end RankingsWithoutFrequencies.Foundations.Choice
