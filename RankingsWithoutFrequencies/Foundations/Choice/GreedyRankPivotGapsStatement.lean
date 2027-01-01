module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Common pivots from occurrence-only comparison words -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Nonempty gaps between pivots, including the two possible end gaps.
Two nonpivots are in the same gap exactly when all comparisons against
the pivots give the same answers. -/
noncomputable def pivotGaps (r : Equiv.Perm V) (P : Finset V) : Finset (Finset V) :=
  (univ \ P).image fun x =>
    (univ \ P).filter (fun y => ∀ p ∈ P, rankComparisonBit r (p,x) = rankComparisonBit r (p,y))

end WeakJoin

/-- At most nk common comparisons suffice to choose at most 2k pivots
from any k observed comparison words. The same choice controls the sum
of squared large gap sizes for every ranking consistent with one of those
words. The number b of initial lists can be any integer at least 40 with
n ≤ bk. -/
def GreedyRankPivotGaps (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ k b : ℕ, 0 < k → k ≤ Fintype.card V → 40 ≤ b → Fintype.card V ≤ b * k →
    ∃ L : Finset (V × V), L.card ≤ Fintype.card V * k ∧
      ∀ A : Finset (Equiv.Perm V), A.card ≤ k →
        ∃ P : Finset V, P.card ≤ 2 * k ∧
          ∀ r : Equiv.Perm V, (∃ a ∈ A, code rankComparisonBit L a = code rankComparisonBit L r) →
            (∑ G ∈ WeakJoin.pivotGaps r P with 2 * b ^ 3 ≤ G.card, G.card ^ 2) ≤
              64 * Fintype.card V

end RankingsWithoutFrequencies.Foundations.Choice
