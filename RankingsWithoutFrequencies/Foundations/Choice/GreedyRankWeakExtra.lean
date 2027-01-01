module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakHidden
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakTripleBlocks

@[expose] public section

/-! # Hiding the zero word as well as the unit words

Append a coordinate and use its unit word as one more common word. A query
that reads this coordinate has room for one fewer of the others. The same
cover that hides the unit words then hides zero.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

variable {I V : Type*} [DecidableEq I] [Fintype V] [LinearOrder V]

/-- A collection of common supports covers a unit at `i` if it contains a
support through `i` whose other coordinates are all omitted. A fresh coordinate
lets this cover hide both zero and all the original units. -/
theorem weakHiddenExtra {t : ℕ} (J : Finset I) (size : t ≤ J.card)
    (a : I) (fresh : a ∉ J)
    (Z : Finset (Finset I)) (large : ∀ U ∈ Z, 2 ≤ U.card)
    (cover : ∀ i ∈ J, ∀ Y ⊆ J, i ∉ Y → J.card ≤ Y.card+t →
      ∃ U ∈ Z, i ∈ U ∧ U ⊆ insert i Y) :
    ∃ C D : Finset (Finset I), C.card = Z.card+1 ∧ D.card = J.card+1 ∧
      Disjoint C D ∧ SameWeakPatterns weakSetBit t (C ∪ D) C := by
  let C := insert ({a} : Finset I) Z
  let D := insert (∅ : Finset I) (J.image fun i => ({i} : Finset I))
  have out (x : I) : ({x} : Finset I) ∉ Z := fun h => by simpa using large _ h
  have zero : (∅ : Finset I) ∉ Z := fun h => by simpa using large _ h
  refine ⟨C,D,card_insert_of_notMem (out a),?_,?_,?_⟩
  · unfold D
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ singleton_injective]
  · refine disjoint_left.mpr ?_
    intro U hc hd
    rcases mem_insert.mp hd with rfl | hu
    · have eq := (mem_insert.mp hc).resolve_right zero
      have := congrArg Finset.card eq
      simp at this
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have ne : i ≠ a := fun e => fresh (e ▸ hi)
    simp [C,ne,out] at hc
  intro S hs f
  have room : J.card ≤ (J \ S).card+t := by
    have count := card_sdiff_add_card_inter J S
    have := card_le_card (show J ∩ S ⊆ S from inter_subset_right)
    omega
  have blank : ∃ U ∈ C, ∀ j ∈ S, j ∉ U := by
    by_cases ha : a ∈ S
    · have strict : (J ∩ S).card < S.card := by
        refine card_lt_card ⟨inter_subset_right,?_⟩
        exact fun sub => fresh (mem_inter.mp (sub ha)).1
      have count := card_sdiff_add_card_inter J S
      have big : J.card < (J \ S).card+t := by omega
      have more : 0 < (J \ S).card := by omega
      obtain ⟨i,hi⟩ := card_pos.mp more
      obtain ⟨U,hu,_,sub⟩ := cover i (mem_sdiff.mp hi).1 ((J \ S).erase i)
        ((erase_subset _ _).trans sdiff_subset) (notMem_erase _ _)
        (by rw [card_erase_of_mem hi]; omega)
      rw [insert_erase hi] at sub
      exact ⟨U,mem_insert_of_mem hu,fun j hj h => (mem_sdiff.mp (sub h)).2 hj⟩
    exact ⟨{a},mem_insert_self _ _,fun j hj h => ha (mem_singleton.mp h ▸ hj)⟩
  constructor
  · rintro ⟨U,hu,hit⟩
    rcases mem_union.mp hu with hc | hd
    · exact ⟨U,hc,hit⟩
    obtain ⟨P,hp,away⟩ := blank
    rcases mem_insert.mp hd with rfl | hx
    · refine ⟨P,hp,fun j hj => ?_⟩
      rw [← hit j hj]
      simp [weakSetBit,away j hj]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases old : i ∈ S
    · obtain ⟨U,hu,inside,sub⟩ := cover i hi (J \ S) sdiff_subset
        (fun h => (mem_sdiff.mp h).2 old) room
      refine ⟨U,mem_insert_of_mem hu,fun j hj => ?_⟩
      rw [← hit j hj]
      apply decide_eq_decide.mpr
      rw [mem_singleton]
      exact ⟨fun h => (mem_insert.mp (sub h)).resolve_right
        (fun h' => (mem_sdiff.mp h').2 hj), fun e => e.symm ▸ inside⟩
    refine ⟨P,hp,fun j hj => ?_⟩
    have ne : j ≠ i := fun e => old (e ▸ hj)
    rw [← hit j hj]
    simp [weakSetBit,ne,away j hj]
  · rintro ⟨U,hu,hit⟩
    exact ⟨U,mem_union_left _ hu,hit⟩

/-- All t+2 private rankings can be hidden simultaneously by one more
common ranking than the minimum for a split of t+1 against one. -/
theorem weakHiddenRankTwoExtra (t : ℕ) (room : t+3 ≤ Fintype.card V) :
    ∃ Z U : Finset (Equiv.Perm V), Z.card = (t+1).choose 2 + 1 ∧ U.card = t+2 ∧
      Disjoint Z U ∧ SameRankPatterns t (Z ∪ U) Z := by
  let a : Fin (t+2) := 0
  let J := univ.erase a
  have len : J.card = t+1 := by simp [J]
  have large (U) (hu : U ∈ J.powersetCard 2) : 2 ≤ U.card := (mem_powersetCard.mp hu).2.ge
  have cover (i) (hi : i ∈ J) (Y : Finset (Fin (t+2))) (sub : Y ⊆ J) (out : i ∉ Y)
      (hs : J.card ≤ Y.card+t) : ∃ U ∈ J.powersetCard 2, i ∈ U ∧ U ⊆ insert i Y := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Y.card by omega)
    have ne : i ≠ j := fun e => out (e.symm ▸ hj)
    exact ⟨{i,j},mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,sub hj],card_pair ne⟩,
      mem_insert_self _ _,by simp [insert_subset_iff,hj]⟩
  obtain ⟨C,D,c,d,away,h⟩ := weakHiddenExtra J (by omega) a (notMem_erase _ _) _ large cover
  obtain ⟨Z,U,z,u,dis,same⟩ := weakHiddenRankings (V := V)
    (by rw [Fintype.card_fin]; omega) away h
  exact ⟨Z,U,by rw [z,c,card_powersetCard,len],by rw [u,d,len],dis,same⟩

/-- A cover by pairs and triples with an additional coordinate hides
all t+3 private rankings simultaneously. -/
theorem weakHiddenRankThreeExtra (t : ℕ) (room : t+4 ≤ Fintype.card V) :
    ∃ Z U : Finset (Equiv.Perm V), Z.card = (t+1).choose 2 + ((t-1) ⌈/⌉ 3) + 1 ∧
      U.card = t+3 ∧ Disjoint Z U ∧ SameRankPatterns t (Z ∪ U) Z := by
  let a : Fin (t+3) := 0
  let J := univ.erase a
  have len : J.card = t+2 := by simp [J]
  obtain ⟨P,num,large,blocks⟩ := WeakSections.common_blocks J t len
  have cover (i) (hi : i ∈ J) (Y : Finset (Fin (t+3))) (sub : Y ⊆ J) (out : i ∉ Y)
      (hs : J.card ≤ Y.card+t) : ∃ U ∈ P, i ∈ U ∧ U ⊆ insert i Y := by
    obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < Y.card by omega)
    obtain ⟨U,hu,hit,small⟩ := blocks i hi j (sub hj) k (sub hk)
      (fun e => out (e.symm ▸ hj)) (fun e => out (e.symm ▸ hk)) jk
    exact ⟨U,hu,hit,small.trans (by simp [insert_subset_iff,hj,hk])⟩
  obtain ⟨C,D,c,d,away,h⟩ := weakHiddenExtra J (by omega) a (notMem_erase _ _) _ large cover
  obtain ⟨Z,U,z,u,dis,same⟩ := weakHiddenRankings (V := V)
    (by rw [Fintype.card_fin]; omega) away h
  exact ⟨Z,U,by rw [z,c,num],by rw [u,d,len],dis,same⟩

end RankingsWithoutFrequencies.Foundations.Choice
