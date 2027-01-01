module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSortStatement

@[expose] public section

/-! # The comparison-round bound for arbitrary widths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

universe u

/-- With room for y comparisons per name, one can recover a hidden order
on n names in at most C(1 + log₂ n / log₂(1+y)) rounds. The same constant
works for all orders, sets of names, and positive integral budgets. -/
def GreedyRankParallelSort : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ W : Type u, [LinearOrder W] → WeakJoin.ParallelSort W C

end RankingsWithoutFrequencies.Foundations.Choice
