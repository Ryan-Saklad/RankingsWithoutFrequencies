module

public import RankingsWithoutFrequencies.Foundations.Choice.Examples.GreedyRankWeakQueryStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBeta

/-! # Explicit bounds for ten rankings on a thousand names -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open WeakBatch WeakJoin

theorem weakWidthTable : WeakWidthTable := by
  unfold WeakWidthTable
  decide +kernel

/-- The merge procedure uses 16484 rounds of at most 55 width-five queries. -/
theorem greedyRankWeakQueryExample {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakQueryExample V := by
  intro size
  have rounds : mergeRounds 1000 5 = 16484 := by decide +kernel
  have cost : roundCost 5 10 = 55 := by decide
  refine ⟨cost,rounds,?_,by decide⟩
  have plan := greedyRankWideBeta V 5 10 (by unfold Admissible; omega)
  rw [size,cost,rounds,show 55*16484 = 906620 by decide] at plan
  obtain ⟨T,hT,ok⟩ := plan
  refine ⟨T,hT,fun A hA => ok A ?_⟩
  change A.card = 10 at hA
  exact ⟨Finset.card_pos.mp (by omega), hA.le, Or.inr hA⟩

end RankingsWithoutFrequencies.Foundations.Choice.Examples
