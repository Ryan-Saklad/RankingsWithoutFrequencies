module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeChosenStatement

@[expose] public section

/-! # Independence of slope classes under arbitrary relabelling -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch RankSlope

variable {V F B D J : Type*} [LinearOrder V] [Field F] [LinearOrder F]
    [Fintype B] [LinearOrder B] [LinearOrder D]

/-- A grid with at least two distinct rows separates the choices of slope
and of all within-line permutations. Every comparison has at most one
variable slope class, even after a permutation of the names. -/
theorem RankSlope.chosen_properties (u : B ↪ F) (e : ((F ×ₗ B) ⊕ₗ D) ≃o V)
    (labels : Equiv.Perm V) (slope : J ↪ F) (rows : 2 ≤ Fintype.card B) :
    let r := RankSlope.chosen u e labels slope
    (∀ j l p z, r j p = r l z → j = l ∧ p = z) ∧
      SingleVariable rankComparisonBit r := by
  have nz : ∃ i, u i ≠ 0 := by
    obtain ⟨a,_,b,_,ne⟩ := one_lt_card.mp
      (show 1 < (univ : Finset B).card by rw [card_univ]; exact rows)
    by_contra! all
    exact ne (u.injective ((all a).trans (all b).symm))
  constructor
  · intro j l p z same
    have eq : board u e (slope j) p = board u e (slope l) z := by
      ext x
      have h := congrArg (fun f : Equiv.Perm V => f (labels.symm x)) same
      simpa [chosen] using h
    obtain ⟨hs,hp⟩ := board_injective u e nz eq
    exact ⟨slope.injective hs,hp⟩
  · intro i j l p p' z z' left right
    exact slope.injective (board_unique u e (labels i.1,labels i.2)
      (x := slope j) (y := slope l) (p := p) (p' := p') (q := z) (q' := z') left right)

/-- The successful-input bound applies to every specified hard family. -/
theorem greedyRankSlopeChosen [Fintype V] [Fintype F] [Fintype J] [DecidableEq J] :
    GreedyRankSlopeChosen V F B D J := by
  intro u e labels slope rows r Z outside H
  obtain ⟨sep,key⟩ := RankSlope.chosen_properties u e labels slope rows
  obtain ⟨inj,sz⟩ := choicePopulation_properties r Z sep outside
  refine ⟨?_,?_,?_⟩
  · unfold H
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,
      Fintype.card_fun,Fintype.card_perm,← pow_mul]
  · intro A ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    exact sz c
  · intro t q T paths
    exact key.count_choice Z inj t q T (fun c => paths _ (mem_image_of_mem _ (mem_univ c)))

end RankingsWithoutFrequencies.Foundations.Choice
