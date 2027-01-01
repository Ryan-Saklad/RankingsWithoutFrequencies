module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideGap
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideTransfer

@[expose] public section

/-! # Individual tasks for all remaining gaps -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

variable {V : Type*} [LinearOrder V] {b y d : ℕ}

/-- Reading all ordered pairs at once sorts each remaining gap when
the allowance per name covers the entire gap. -/
theorem smallGapSort_of_large_width (wide : 2*b^3 ≤ y) : SmallGapSort V b y 1 := by
  intro U _ hu
  refine ⟨.ask (U ×ˢ U) (fun f => .done f),?_⟩
  intro r
  refine ⟨le_rfl,?_,?_⟩
  · intro S hs
    simp [QueryTree.queries] at hs
    subst S
    rw [card_product]
    exact Nat.mul_le_mul_left _ (hu.le.trans wide)
  · intro p hp
    simp [QueryTree.run, parallelBits, hp]

variable [Fintype V] {P : Finset V} {L : Finset (V × V)} {D : Set (Equiv.Perm V)}

/-- Sorting only the nontrivial small gaps distinguishes all individuals
still compatible with each observed word. The per-word width is at most
ny because the gaps are disjoint, even when they have different sizes. -/
theorem SmallGapSort.identifies (sort : SmallGapSort V b y d)
    (pivot : P ×ˢ univ ⊆ L) (bulk : ∀ r ∈ D, largeGapPairs r P b ⊆ L) :
    ParallelIdentification (Finset V) rankComparisonBit D L (Fintype.card V * y) d := by
  intro x hx
  let F := (pivotGaps x P).filter fun G => 2 ≤ G.card ∧ G.card < 2*b^3
  let _ : Nonempty (QueryTree (Finset (V × V)) (V × V → Bool) (V × V → Bool)) :=
    ⟨.done fun _ => false⟩
  choose! T fit using sort
  refine ⟨F,fun G => G.card * y,T,?_,?_,?_⟩
  · rw [← sum_mul]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (pivotGaps_sum_le x P))
    exact sum_le_sum_of_subset (filter_subset _ _)
  · intro r _ _ G hg
    have cond := (mem_filter.mp hg).2
    have h := fit G cond.1 cond.2 r
    exact ⟨h.1,h.2.1⟩
  intro r _ er s _ es runs
  have eq := er.trans es.symm
  refine eq_of_gap_orders pivot eq ?_
  intro G hg a ha c hc le
  have H : G ∈ pivotGaps x P := (pivotGaps_congr pivot er) ▸ hg
  by_cases big : 2*b^3 ≤ G.card
  · have tested : (a,c) ∈ L := bulk x hx (mem_biUnion.mpr
      ⟨G,mem_filter.mpr ⟨H,big⟩,mem_product.mpr ⟨ha,hc⟩⟩)
    have h := congrFun eq ⟨(a,c),tested⟩
    have same : r a ≤ r c ↔ s a ≤ s c := by
      simpa [WeakBatch.code,rankComparisonBit] using h
    exact same.mp le
  by_cases two : 2 ≤ G.card
  · have small : G.card < 2*b^3 := lt_of_not_ge big
    have mem : (a,c) ∈ G ×ˢ G := mem_product.mpr ⟨ha,hc⟩
    have out := congrFun (runs G (mem_filter.mpr ⟨H,two,small⟩)) (a,c)
    rw [(fit G two small r).2.2 _ mem,(fit G two small s).2.2 _ mem] at out
    exact (show r a ≤ r c ↔ s a ≤ s c by simpa [rankComparisonBit] using out).mp le
  have singleton : G.card ≤ 1 := by omega
  rw [card_le_one.mp singleton a ha c hc]

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
