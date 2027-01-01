module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExampleCapStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExamplePatterns
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeak
import Mathlib.Tactic

@[expose] public section

/-! # Capped supports and a hidden all-zero ranking

If both distinct populations attain the smallest possible size t+1, the
equal-size theorem applies. For populations of sizes t+1 and t+2, an
unqueried coordinate lets a singleton word imitate the new all-zero word.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankPanel.Cube RankBlocks
open scoped Classical

theorem greedyRankWeakExampleCap {V : Type*} [Finite V] [LinearOrder V] :
    GreedyRankWeakExampleCap V := by
  intro t A B same ne
  have left := SameWeakPatterns.card_gt same rankComparisonBit_injective ne
  have right := (SameWeakPatterns.symm same).card_gt rankComparisonBit_injective ne.symm
  refine ⟨left,right,fun ht => ?_⟩
  by_contra! small
  exact ne (greedyRankWeak t A B (by omega) same (Or.inl (by omega)))

theorem greedyRankWeakExampleNested : GreedyRankWeakExampleNested := by
  intro t
  let one (j : Fin (t+1)) (i : Fin (t+1)) := decide (i = j)
  let zero : Fin (t+1) → Bool := fun _ => false
  let A := univ.image fun j => promote (one j)
  have inj : Function.Injective (fun j => promote (one j)) := by
    intro i j h
    have eq := congrArg answers h
    rw [RankPairParity.recover,RankPairParity.recover] at eq
    simpa [one] using congrFun eq i
  have size : A.card = t+1 := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have outside : promote zero ∉ A := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    have words := congrArg answers eq
    rw [RankPairParity.recover,RankPairParity.recover] at words
    have absurd := congrFun words j
    simp [one,zero] at absurd
  have same : SameRankMenuPatterns t A (insert (promote zero) A) := by
    intro S small f
    constructor
    · rintro ⟨x,hx,fit⟩
      exact ⟨x,mem_insert_of_mem hx,fit⟩
    · rintro ⟨x,hx,fit⟩
      rcases mem_insert.mp hx with rfl|mem
      · choose block keep using (winner_depends_on_one_block (A := Fin (t+1)) (L := Bool))
        have count := (card_image_le (s := S) (f := block)).trans small
        obtain ⟨j,missing⟩ : ∃ j, j ∉ S.image block := by
          by_contra! cover
          have h := card_le_card (show univ ⊆ S.image block from fun j _ => cover j)
          rw [card_univ,Fintype.card_fin] at h
          omega
        refine ⟨promote (one j),mem_image.mpr ⟨j,mem_univ _,rfl⟩,fun i hi => ?_⟩
        have ne : block i ≠ j := fun h => missing (h ▸ mem_image_of_mem block hi)
        exact (keep i (one j) zero (by simp [one,zero,ne])).trans (fit i hi)
      · exact ⟨x,mem,fit⟩
  exact ⟨A,_,size,by rw [card_insert_of_notMem outside,size],ssubset_insert outside,
    same,same.comparisons⟩

theorem greedyRankWeakExampleCapSharp : GreedyRankWeakExampleCapSharp := by
  intro t k same menus pairs
  constructor
  · intro identify
    by_cases ht : 2 ≤ t
    · right
      refine ⟨ht,?_⟩
      obtain ⟨A,B,a,b,sub,agree,_⟩ := greedyRankWeakExampleNested t
      by_contra! large
      have eq := identify A B (by omega) (by omega) (menus A B agree)
      exact sub.2 eq.ge
    · left
      obtain ⟨A,B,a,b,_,ne,agree,_⟩ := greedyRankWeakExampleParity t
      have exp : 2^t = t+1 := by interval_cases t <;> decide
      by_contra! large
      exact ne (identify A B (by omega) (by omega) (menus A B agree))
  · intro small A B a b h
    by_contra ne
    obtain ⟨left,_,large⟩ := greedyRankWeakExampleCap t A B (pairs A B h) ne
    rcases small with small | ⟨ht,small⟩
    · omega
    · specialize large ht
      omega

end RankingsWithoutFrequencies.Foundations.Choice
