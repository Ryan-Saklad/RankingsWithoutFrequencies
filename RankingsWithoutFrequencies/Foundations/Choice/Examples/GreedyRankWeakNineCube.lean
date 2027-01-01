module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubeProfile
public import RankingsWithoutFrequencies.Foundations.Choice.Examples.GreedyRankWeakNineBoundary

/-! # The minimum common part in the five-dimensional cube -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open Finset

/-- The origin, the five units, and three pairs sharing coordinate zero. -/
def nineCubeFamily : Finset (Finset (Fin 5)) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {0,1}, {0,2}, {0,3}}

theorem nineCubeFamily_card : nineCubeFamily.card = 9 := by decide

set_option maxHeartbeats 800000 in
theorem nineCubeFamily_boundary : (weakCubeBoundary nineCubeFamily).card = 13 := by
  decide +kernel

/-- The weak reports of width four on five bits require at least thirteen
common words when the total number of private words is nine, with equality. -/
theorem weakNineCube : IsLeast (weakCubeOverlaps (Fin 5) 4 9) 13 := by
  have n : Fintype.card (Fin 5) = 4+1 := Fintype.card_fin _
  obtain ⟨A,B,h,diff,meet⟩ := (weakPatternCube 4 n nineCubeFamily).1
  refine ⟨⟨A,B,h,by rw [diff,nineCubeFamily_card],by rw [meet,nineCubeFamily_boundary]⟩, ?_⟩
  intro c hc
  obtain ⟨M,hm,hb⟩ := weakCubeOverlaps.bound n hc
  have := cubeNeighborhood_nine (s := univ) (card_univ.trans n) hm
  omega

end RankingsWithoutFrequencies.Foundations.Choice.Examples
