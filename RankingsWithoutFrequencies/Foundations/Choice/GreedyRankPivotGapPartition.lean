module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapsStatement

@[expose] public section

/-! # The intervals determined by comparisons with pivots -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {r : Equiv.Perm V}
  {P G : Finset V} {x y z : V}

/-- A nonpivot lies in the gap of x exactly when it has the same answers
as x to all comparisons against pivots. -/
theorem pivotGap_mem_iff (hg : G ∈ pivotGaps r P) (hx : x ∈ G) :
    y ∈ G ↔ y ∉ P ∧ ∀ p ∈ P, r p ≤ r x ↔ r p ≤ r y := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hg
  have xbits (p) (hp : p ∈ P) : r p ≤ r a ↔ r p ≤ r x := by
    simpa [rankComparisonBit] using (mem_filter.mp hx).2 p hp
  constructor
  · intro hy
    refine ⟨(mem_sdiff.mp (mem_filter.mp hy).1).2, fun p hp => (xbits p hp).symm.trans ?_⟩
    simpa [rankComparisonBit] using (mem_filter.mp hy).2 p hp
  · rintro ⟨h, eq⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h⟩, fun p hp => ?_⟩
    simpa [rankComparisonBit] using (xbits p hp).trans (eq p hp)

/-- Gaps contain no pivot. -/
theorem pivotGap_disjoint (hg : G ∈ pivotGaps r P) : Disjoint G P :=
  disjoint_left.mpr fun _ h => ((pivotGap_mem_iff hg h).mp h).1

/-- A gap is an interval in the full ranking, even when one of its
endpoints lies at the end of the order. -/
theorem pivotGap_between (hg : G ∈ pivotGaps r P) (hx : x ∈ G) (hz : z ∈ G)
    (hxy : r x ≤ r y) (hyz : r y ≤ r z) : y ∈ G := by
  have answers := ((pivotGap_mem_iff hg hx).mp hz).2
  refine (pivotGap_mem_iff hg hx).mpr ⟨?_, ?_⟩
  · intro hy
    have eq : x = y := r.injective (hxy.antisymm ((answers y hy).mpr hyz))
    exact disjoint_left.mp (pivotGap_disjoint hg) hx (eq.symm ▸ hy)
  · exact fun p hp => ⟨fun h => h.trans hxy, fun h => (answers p hp).mpr (h.trans hyz)⟩

/-- The nonempty gaps are pairwise disjoint. -/
theorem pivotGaps_pairwise (r : Equiv.Perm V) (P : Finset V) :
    (pivotGaps r P : Set (Finset V)).PairwiseDisjoint id := by
  intro G hg H hh ne
  refine disjoint_left.mpr ?_
  intro x hx hx'
  apply ne
  ext y
  exact (pivotGap_mem_iff hg hx).trans (pivotGap_mem_iff hh hx').symm

/-- Every nonpivot belongs to one of the gaps. -/
theorem pivotGaps_union (r : Equiv.Perm V) (P : Finset V) :
    (pivotGaps r P).biUnion id = univ \ P := by
  ext x
  constructor
  · intro hx
    obtain ⟨G, hg, h⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (pivotGap_disjoint hg) h⟩
  · intro hx
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx, mem_filter.mpr ⟨hx, fun _ _ => rfl⟩⟩

/-- The total length of the gaps is the number of nonpivots. -/
theorem pivotGaps_sum (r : Equiv.Perm V) (P : Finset V) :
    (∑ G ∈ pivotGaps r P, G.card) = Fintype.card V - P.card := by
  have h := card_biUnion (pivotGaps_pairwise r P)
  rw [pivotGaps_union, card_sdiff_of_subset (subset_univ _), card_univ] at h
  exact h.symm

theorem pivotGaps_sum_le (r : Equiv.Perm V) (P : Finset V) :
    (∑ G ∈ pivotGaps r P, G.card) ≤ Fintype.card V :=
  (pivotGaps_sum r P).trans_le (Nat.sub_le _ _)

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
