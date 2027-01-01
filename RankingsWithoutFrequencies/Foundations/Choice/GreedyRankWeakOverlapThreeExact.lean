module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapThree
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakTripleBlocks
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakUnits
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthEncoding

@[expose] public section

/-! # Attaining the t+3 overlap bound by rankings

Use all unit words against zero on t+2 coordinates. Any query of width
at most t omits two coordinates. Together with any queried coordinate
these furnish a common word matching its unit vector on the query.
The finite-width ranking encoding transports both populations.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

/-- Two populations attaining the overlap bound, on t+2 binary
coordinates. The construction itself works at every width. -/
theorem weakSetOverlapThree {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℕ) (size : Fintype.card I = t+2) :
    ∃ A B : Finset (Finset I), SameWeakPatterns weakSetBit t A B ∧
      (A \ B).card = t+2 ∧ (B \ A).card = 1 ∧
      (A ∩ B).card = (t+1).choose 2 + ((t-1) ⌈/⌉ 3) := by
  let J := (univ : Finset I)
  let D := J.image fun i => ({i} : Finset I)
  have len : J.card = t+2 := card_univ.trans size
  obtain ⟨Z,num,large,cover⟩ := WeakSections.common_blocks J t len
  have nz : (∅ : Finset I) ∉ Z := by
    intro h
    simpa using large _ h
  have nd : (∅ : Finset I) ∉ D := by simp [D]
  have dis : Disjoint Z D := by
    refine disjoint_left.mpr ?_
    intro U hu hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    simpa using large _ hu
  have common : (Z ∪ D) ∩ insert ∅ Z = Z := by
    ext U
    simp only [mem_inter,mem_union,mem_insert]
    exact ⟨fun ⟨h,g⟩ => g.elim (fun e => h.elim id (fun d => (nd (e ▸ d)).elim)) id,
      fun h => ⟨.inl h,.inr h⟩⟩
  have units : D.card = t+2 := (card_image_of_injective _ singleton_injective).trans len
  refine ⟨Z ∪ D,insert ∅ Z,?_,?_,?_,congrArg card common |>.trans num⟩
  · intro S hs f
    have many : 1 < (J \ S).card := by
      have := card_sdiff_add_card_eq_card (show S ⊆ J from subset_univ _)
      omega
    obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp many
    obtain ⟨jj,mj⟩ := mem_sdiff.mp hj
    obtain ⟨jk',mk⟩ := mem_sdiff.mp hk
    constructor
    · rintro ⟨U,hu,hit⟩
      rcases mem_union.mp hu with hu | hd
      · exact ⟨U,mem_insert_of_mem hu,hit⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      by_cases old : i ∈ S
      · have ij : i ≠ j := fun e => mj (e ▸ old)
        have ik : i ≠ k := fun e => mk (e ▸ old)
        obtain ⟨U,hu,ui,sub⟩ := cover i hi j jj k jk' ij ik jk
        refine ⟨U,mem_insert_of_mem hu,fun a ha => ?_⟩
        rw [← hit a ha]
        apply decide_eq_decide.mpr
        rw [mem_singleton]
        constructor
        · intro h
          have aj : a ≠ j := fun e => mj (e ▸ ha)
          have ak : a ≠ k := fun e => mk (e ▸ ha)
          simpa [aj,ak] using sub h
        · exact fun e => e.symm ▸ ui
      · refine ⟨∅,mem_insert_self _ _,fun a ha => ?_⟩
        have ne : a ≠ i := fun e => old (e ▸ ha)
        rw [← hit a ha]
        simp [weakSetBit,ne]
    · rintro ⟨U,hu,hit⟩
      rcases mem_insert.mp hu with rfl | hu
      · refine ⟨{j},mem_union_right _ (mem_image_of_mem _ jj),fun a ha => ?_⟩
        have aj : a ≠ j := fun e => mj (e ▸ ha)
        rw [← hit a ha]
        simp [weakSetBit,aj]
      exact ⟨U,mem_union_left _ hu,hit⟩
  · have count := card_sdiff_add_card_inter (Z ∪ D) (insert ∅ Z)
    rw [common, card_union_of_disjoint dis,units] at count
    omega
  · have count := card_sdiff_add_card_inter (insert ∅ Z) (Z ∪ D)
    rw [inter_comm, common, card_insert_of_notMem nz] at count
    omega

/-- At least t+3 names suffice to attain the exact overlap bound
with t+3 private rankings. -/
theorem greedyRankWeakOverlapThree {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakOverlapThree V := by
  intro t ht room c
  refine ⟨weakPatternOverlapThree rankComparisonBit rankComparisonBit_injective t ht,?_⟩
  obtain ⟨A,B,same,left,right,meet⟩ := weakSetOverlapThree t (Fintype.card_fin (t+2))
  obtain ⟨E,transfer⟩ := greedyRankFiniteWidthEncoding (V := V) (I := Fin (t+2))
    weakSetBit weakSetBit_injective (by rw [Fintype.card_fin]; omega)
  refine ⟨A.map E,B.map E,(transfer _ _ _).mpr same,?_,?_,?_⟩
  · rwa [← Finset.map_sdiff,card_map]
  · rwa [← Finset.map_sdiff,card_map]
  · rw [← map_inter,card_map,meet]

end RankingsWithoutFrequencies.Foundations.Choice
