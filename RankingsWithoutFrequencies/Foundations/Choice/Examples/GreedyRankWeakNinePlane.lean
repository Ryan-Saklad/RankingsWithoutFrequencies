module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakNineStatement

/-! # A finite affine plane on nine points -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open Finset

/-- Four parallel classes, with nine points in row-major order. -/
def nineLines : Finset (Finset (Fin 9)) :=
  {{0,1,2}, {3,4,5}, {6,7,8},
   {0,3,6}, {1,4,7}, {2,5,8},
   {0,4,8}, {1,5,6}, {2,3,7},
   {0,5,7}, {1,3,8}, {2,4,6}}

theorem nineLines_card : nineLines.card = 12 := by decide

theorem nineLines_size : ∀ l ∈ nineLines, l.card = 3 := by decide +kernel

theorem nineLines_degree : ∀ p : Fin 9, (nineLines.filter fun l => p ∈ l).card = 4 := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem nineLines_pair : ∀ p q : Fin 9, p ≠ q →
    (nineLines.filter fun l => p ∈ l ∧ q ∈ l).card = 1 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem cover_five : ∀ S ∈ (univ : Finset (Fin 9)).powersetCard 5,
    ∃ l ∈ nineLines, l ⊆ S := by
  decide +kernel

/-- Any five points contain a line of the plane. -/
theorem nineLines_cover (S : Finset (Fin 9)) (h : 5 ≤ S.card) : ∃ l ∈ nineLines, l ⊆ S := by
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq h
  obtain ⟨l,hl,hs⟩ := cover_five T (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
  exact ⟨l,hl,hs.trans sub⟩

/-- A queried unit is matched by a line through its point avoiding the
other at most three coordinates. An unqueried unit uses a line outside
the entire query. -/
theorem nineLines_match (J : Finset (Fin 9)) (hj : J.card ≤ 4) (p : Fin 9) :
    ∃ l ∈ nineLines, ∀ i ∈ J, i ∈ l ↔ i = p := by
  by_cases hp : p ∈ J
  · let block (q : Fin 9) := if h : p = q then (∅ : Finset (Fin 9)) else
      (card_eq_one.mp (nineLines_pair p q h)).choose
    obtain ⟨l,hl,free⟩ := exists_mem_notMem_of_card_lt_card
      (show ((J.erase p).image block).card < (nineLines.filter fun l => p ∈ l).card by
        rw [nineLines_degree]
        exact card_image_le.trans_lt ((card_erase_lt_of_mem hp).trans_le hj))
    obtain ⟨hl,hpl⟩ := mem_filter.mp hl
    refine ⟨l,hl,fun i hi => ⟨fun hil => ?_,fun e => e.symm ▸ hpl⟩⟩
    by_contra h
    apply free
    refine mem_image.mpr ⟨i,mem_erase.mpr ⟨h,hi⟩,?_⟩
    dsimp [block]
    rw [dite_eq_right (Ne.symm h)]
    have hit : l ∈ nineLines.filter (fun l => p ∈ l ∧ i ∈ l) :=
      mem_filter.mpr ⟨hl,hpl,hil⟩
    rw [(card_eq_one.mp (nineLines_pair p i (Ne.symm h))).choose_spec] at hit
    exact (mem_singleton.mp hit).symm
  · have hsize : 5 ≤ Jᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨l,hl,sub⟩ := nineLines_cover _ hsize
    refine ⟨l,hl,fun i hi => iff_of_false (fun hil => mem_compl.mp (sub hil) hi) ?_⟩
    exact fun h => hp (h ▸ hi)

/-- The twelve line supports alone hide the nine units. -/
theorem nineLines_hide :
    SameWeakPatterns weakSetBit 4
      (nineLines ∪ univ.image fun i => ({i} : Finset (Fin 9))) nineLines := by
  intro J hj f
  constructor
  · rintro ⟨x,hx,fit⟩
    rcases mem_union.mp hx with hl|hu
    · exact ⟨x,hl,fit⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    obtain ⟨l,hl,h⟩ := nineLines_match J hj p
    refine ⟨l,hl,fun i hi => ?_⟩
    rw [← fit i hi, weakSetBit, weakSetBit, decide_eq_decide, mem_singleton]
    exact h i hi
  · rintro ⟨x,hx,fit⟩
    exact ⟨x,mem_union_left _ hx,fit⟩

end RankingsWithoutFrequencies.Foundations.Choice.Examples
