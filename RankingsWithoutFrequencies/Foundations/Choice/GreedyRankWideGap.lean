module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBatchStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapPartition
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes

@[expose] public section

/-! # Recovering the full order from pivot comparisons and within-gap orders -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset WeakBatch
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {r s : Equiv.Perm V}
    {P : Finset V} {L : Finset (V × V)} {b : ℕ}

/-- The ordered pairs to read directly in all large gaps. -/
noncomputable def largeGapPairs (r : Equiv.Perm V) (P : Finset V) (b : ℕ) :=
  ((pivotGaps r P).filter (fun G => 2*b^3 ≤ G.card)).biUnion fun G => G ×ˢ G

theorem largeGapPairs_card
    (h : (∑ G ∈ pivotGaps r P with 2*b^3 ≤ G.card, G.card^2) ≤ 64*Fintype.card V) :
    (largeGapPairs r P b).card ≤ 64*Fintype.card V := by
  refine card_biUnion_le.trans ?_
  simpa only [card_product, pow_two] using h

theorem pivot_bit (sub : P ×ˢ univ ⊆ L)
    (eq : code rankComparisonBit L r = code rankComparisonBit L s)
    (p) (hp : p ∈ P) (x : V) : r p ≤ r x ↔ s p ≤ s x := by
  have h := congrFun eq ⟨(p,x),sub (mem_product.mpr ⟨hp,mem_univ _⟩)⟩
  simpa [WeakBatch.code,rankComparisonBit] using h

/-- The set of gaps depends only on the observed pivot bits. -/
theorem pivotGaps_congr (sub : P ×ˢ univ ⊆ L)
    (eq : code rankComparisonBit L r = code rankComparisonBit L s) :
    pivotGaps r P = pivotGaps s P := by
  unfold pivotGaps
  refine image_congr fun x _ => ?_
  ext y
  simp only [mem_filter, rankComparisonBit, decide_eq_decide]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  exact iff_congr (pivot_bit sub eq p hp x) (pivot_bit sub eq p hp y)

/-- The set of large-gap requests depends only on the observed pivot bits. -/
theorem largeGapPairs_congr (sub : P ×ˢ univ ⊆ L)
    (eq : code rankComparisonBit L r = code rankComparisonBit L s) :
    largeGapPairs r P b = largeGapPairs s P b := by
  unfold largeGapPairs
  rw [pivotGaps_congr sub eq]

/-- If two permutations give opposite answers, a pivot either
separates the names in both orders, which forces the answers to agree,
or the two names lie in a common gap. -/
theorem le_of_gap_le (sub : P ×ˢ univ ⊆ L)
    (eq : code rankComparisonBit L r = code rankComparisonBit L s)
    (gaps : ∀ G ∈ pivotGaps r P, ∀ a ∈ G, ∀ c ∈ G, r a ≤ r c → s a ≤ s c)
    {a c : V} (h : r a ≤ r c) : s a ≤ s c := by
  by_contra bad
  have inv := lt_of_not_ge bad
  have same (p) (hp : p ∈ P) : r p ≤ r a ↔ r p ≤ r c :=
    ⟨fun u => u.trans h,fun u => (pivot_bit sub eq p hp a).mpr
      (((pivot_bit sub eq p hp c).mp u).trans inv.le)⟩
  have na : a ∉ P := fun ha => bad ((pivot_bit sub eq a ha c).mp h)
  have nc : c ∉ P := fun hc =>
    bad (le_of_eq (congrArg s (r.injective (h.antisymm ((same c hc).mpr le_rfl)))))
  have mem : a ∈ (pivotGaps r P).biUnion id := by
    rw [pivotGaps_union]
    exact mem_sdiff.mpr ⟨mem_univ _,na⟩
  obtain ⟨G,hG,ha⟩ := mem_biUnion.mp mem
  exact bad (gaps G hG a ha c ((pivotGap_mem_iff hG ha).mpr ⟨nc,same⟩) h)

/-- All pivot comparisons together with the orders in each of the
resulting gaps determine one permutation of a finite ordered type. -/
theorem eq_of_gap_orders (sub : P ×ˢ univ ⊆ L)
    (eq : code rankComparisonBit L r = code rankComparisonBit L s)
    (gaps : ∀ G ∈ pivotGaps r P, ∀ a ∈ G, ∀ c ∈ G, r a ≤ r c → s a ≤ s c) :
    r = s := by
  have le {a c : V} (h : r a ≤ r c) := le_of_gap_le sub eq gaps h
  apply rank_eq_of_comparisons
  intro a c
  refine ⟨fun h => le h,fun h => le_of_not_gt fun rev => ?_⟩
  exact rev.ne (congrArg r (s.injective ((le rev.le).antisymm h)))

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
