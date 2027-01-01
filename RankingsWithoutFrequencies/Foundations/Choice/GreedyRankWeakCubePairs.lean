module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCube
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapTail

@[expose] public section

/-! # One additional pair in a radius-one ball

Adding a pair to the origin and the unit vectors removes that pair from
the boundary and adds all triples containing it. This gives an example
with t+3 private rankings on t+2 names, attaining the lower bound at t=3.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] [LinearOrder V]

omit [Fintype I] in
private theorem flip (U : Finset I) (i : I) :
    U ∆ {i} = if i ∈ U then U.erase i else insert i U := by
  split
  · rename_i hi
    ext j
    by_cases hj : j = i
    · subst j
      simp [mem_symmDiff,hi]
    simp [mem_symmDiff,hj]
  · rename_i hi
    ext j
    by_cases hj : j = i
    · subst j
      simp [mem_symmDiff,hi]
    simp [mem_symmDiff,hj]

/-- Boundary of the origin, the units and one pair. -/
theorem weakCubeBoundary_pair (P : Finset I) (hp : P.card = 2) :
    weakCubeBoundary (insert P (insert ∅ (univ.powersetCard 1))) =
      (univ.powersetCard 2).erase P ∪ ((univ \ P).image fun i => insert i P) := by
  let M : Finset (Finset I) := insert P (insert ∅ (univ.powersetCard 1))
  have mem (U : Finset I) : U ∈ M ↔ U = P ∨ U.card = 0 ∨ U.card = 1 := by
    simp [M]
  ext U
  rw [mem_weakCubeBoundary,mem_union,mem_erase]
  constructor
  · rintro ⟨⟨x,hx,i,rfl⟩,out⟩
    rw [mem] at hx out
    rw [flip] at out ⊢
    split
    · rename_i hi
      rw [ite_eq_left hi] at out
      have id := card_erase_add_one hi
      have pos := card_pos.mpr (show x.Nonempty from ⟨i,hi⟩)
      rcases hx with rfl | e | e <;> exfalso <;> omega
    · rename_i hi
      rw [ite_eq_right hi,card_insert_of_notMem hi] at out
      rcases hx with rfl | e | e
      · exact .inr (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,rfl⟩)
      · omega
      · exact .inl ⟨fun eq => out (.inl eq), mem_powersetCard.mpr
          ⟨subset_univ _,by rw [card_insert_of_notMem hi,e]⟩⟩
  · rintro (⟨ne,hU⟩ | hU)
    · have size := (mem_powersetCard.mp hU).2
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
      refine ⟨⟨U.erase i,(mem _).mpr (.inr (.inr ?_)),i,?_⟩,?_⟩
      · rw [card_erase_of_mem hi,size]
      · rw [flip,ite_eq_right (notMem_erase _ _),insert_erase hi]
      · rw [mem]
        simp [size,ne]
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
      have out := (mem_sdiff.mp hi).2
      have size : (insert i P).card = 3 := by rw [card_insert_of_notMem out,hp]
      refine ⟨⟨P,(mem _).mpr (.inl rfl),i,by rw [flip,ite_eq_right out]⟩,?_⟩
      rw [mem]
      rintro (e|e|e)
      · rw [e,hp] at size
        omega
      · omega
      · omega

/-- On t+2 names the cube example needs binom(t+1,2)+t−2 common
rankings when there are t+3 private rankings. -/
theorem rankOverlapCubePair (t : ℕ) (ht : 2 ≤ t) (room : t+2 ≤ Fintype.card V) :
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A ∆ B).card = t+3 ∧ (A ∩ B).card = (t+1).choose 2 + t-2 := by
  let J := (univ : Finset (Fin (t+1)))
  have n : J.card = t+1 := card_univ.trans (Fintype.card_fin _)
  obtain ⟨P,sub,hp⟩ := exists_subset_card_eq (show 2 ≤ J.card by omega)
  let M := insert P (insert ∅ (J.powersetCard 1))
  have count : M.card = t+3 := by
    have non : P ≠ ∅ := ne_empty_iff_nonempty.mpr (card_pos.mp (by omega))
    have no : P ∉ insert ∅ (J.powersetCard 1) := by simp [non,hp]
    unfold M
    rw [card_insert_of_notMem no,card_insert_of_notMem (by simp),card_powersetCard,n,
      Nat.choose_one_right]
  have boundary : (weakCubeBoundary M).card = (t+1).choose 2 + t-2 := by
    let T := (J \ P).image fun i => insert i P
    have triples (U) (hU : U ∈ T) : U.card = 3 := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2,hp]
    have dis : Disjoint ((J.powersetCard 2).erase P) T := by
      refine disjoint_left.mpr ?_
      intro U hu hu'
      have := (mem_powersetCard.mp (mem_erase.mp hu).2).2
      have := triples _ hu'
      omega
    have len : T.card + 2 = J.card := by
      have inj : Set.InjOn (fun i => insert i P) ↑(J \ P) := by
        intro i hi j _ eq
        change insert i P = insert j P at eq
        have e : i ∈ insert j P := by rw [← eq]; exact mem_insert_self _ _
        exact (mem_insert.mp e).resolve_right (mem_sdiff.mp hi).2
      unfold T
      rw [card_image_iff.mpr inj,← hp,card_sdiff_add_card_eq_card sub]
    have pp : P ∈ J.powersetCard 2 := mem_powersetCard.mpr ⟨sub,hp⟩
    have pos := card_pos.mpr (show (J.powersetCard 2).Nonempty from ⟨P,pp⟩)
    rw [card_powersetCard,n] at pos
    rw [show weakCubeBoundary M = _ from weakCubeBoundary_pair P hp,
      card_union_of_disjoint dis,card_erase_of_mem pp,card_powersetCard,n]
    omega
  obtain ⟨A,B,same,diff,meet⟩ := (weakPatternCube t (Fintype.card_fin (t+1)) M).1
  obtain ⟨E,transfer⟩ := greedyRankFiniteWidthEncoding (V := V) (I := Fin (t+1))
    weakSetBit weakSetBit_injective (by rw [Fintype.card_fin]; omega)
  refine ⟨A.map E,B.map E,(transfer t _ _).mpr same,?_,?_⟩
  · rw [Finset.symmDiff_def,← Finset.map_sdiff,← Finset.map_sdiff,← map_union,card_map,
      ← Finset.symmDiff_def,diff,count]
  · rw [← map_inter,card_map,meet,boundary]

/-- Exact residual cases for widths two and three. In the last case
five names already suffice for the minimum overlap of seven. -/
theorem greedyRankWeakSmallOverlap : GreedyRankWeakSmallOverlap V := by
  refine ⟨rankOverlapTwo,fun room => ⟨rankOverlapCubePair 3 (by decide) room,?_⟩⟩
  rintro _ ⟨A,B,h,sz,rfl⟩
  exact weakPatternOverlapThree rankComparisonBit rankComparisonBit_injective 3
    (by decide) A B h sz

end RankingsWithoutFrequencies.Foundations.Choice
