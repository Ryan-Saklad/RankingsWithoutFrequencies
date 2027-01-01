module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideMergeStatement

/-! # Numerical width and query counts -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open WeakBatch WeakJoin

/-- The bit length, exact-size width, capped width and `k+1` for
`1≤k≤10`, in that order. -/
def WeakWidthTable : Prop :=
  (List.range 10).map (fun i => (Nat.log 2 (i+1)+1, knownWidth (i+1),
    capWidth (i+1), i+2)) =
    [(1,1,1,2), (2,2,2,3), (2,2,2,4), (3,3,3,5), (3,3,4,6),
     (3,3,5,7), (3,4,6,8), (4,4,7,9), (4,5,8,10), (4,5,9,11)]

/-- Ten rankings on a thousand names are recoverable in at most 906620
queries of width five. The last equality evaluates the comparison budget
`1+k(n−1)(n−2)/2` in Mao and Wu, Theorem 2.7. -/
def GreedyRankWeakQueryExample (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  Fintype.card V = 1000 →
    roundCost 5 10 = 55 ∧ mergeRounds 1000 5 = 16484 ∧
    Solves (rankComparisonBit (V := V)) {A | A.card = 10}
      (fun A out => out = A) 5 906620 ∧
    1 + 10*(1000-1)*(1000-2)/2 = (4985011 : ℕ)

end RankingsWithoutFrequencies.Foundations.Choice.Examples
