module

public import RankingsWithoutFrequencies.Foundations.Choice.Examples.GreedyRankWeakNineCube
public import RankingsWithoutFrequencies.Foundations.Choice.Examples.GreedyRankWeakNinePlane

/-! # Nine private rankings with a smaller common part than on five bits -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open Finset

/-- A common part of twelve is sufficient on nine coordinates, while
exactly thirteen are needed on five coordinates. -/
theorem weakNinePointGap : WeakNinePointGap :=
  ⟨⟨nineLines,nineLines_card,nineLines_size,nineLines_degree,nineLines_pair,
    nineLines_cover,nineLines_hide⟩, weakNineCube⟩

/-- Twelve common rankings hide all nine private rankings and hence
realize any split of the nine at width four. -/
theorem greedyRankWeakNine {V : Type*} [Fintype V] [LinearOrder V] : GreedyRankWeakNine V := by
  intro room a b hab
  let U := univ.image fun i => ({i} : Finset (Fin 9))
  have dis : Disjoint nineLines U := by
    refine disjoint_left.mpr ?_
    intro l hl hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have := nineLines_size _ hl
    simp at this
  have sz : U.card = 9 := by
    unfold U
    rw [card_image_of_injective _ Finset.singleton_injective, card_univ, Fintype.card_fin]
  obtain ⟨C,D,hC,hD,away,same⟩ := weakHiddenRankings (V := V)
    (by rw [Fintype.card_fin]; omega) dis nineLines_hide
  obtain ⟨A,B,h,ha,hb,hc⟩ := SameWeakPatterns.hidden_partition same away
    (show a+b ≤ D.card by omega)
  have meet : (A ∩ B).card = 12 := by rw [hc,hC,nineLines_card]
  refine ⟨A,B,h,ha,hb,meet,fun c hcc => ?_⟩
  have := weakNineCube.2 hcc
  omega

end RankingsWithoutFrequencies.Foundations.Choice.Examples
