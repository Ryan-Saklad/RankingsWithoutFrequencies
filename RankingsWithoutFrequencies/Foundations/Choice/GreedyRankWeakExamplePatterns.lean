module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExampleStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifySupport
import Mathlib.Tactic

@[expose] public section

/-! # Passing from laws to sets of menus and comparisons -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankPanel.Cube RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [LinearOrder V] {t : ℕ}

/-- Sets of menu patterns determine sets of comparison patterns at the same order. -/
theorem SameRankMenuPatterns.comparisons {A B : Finset (Equiv.Perm V)}
    (same : SameRankMenuPatterns t A B) : SameRankPatterns t A B := by
  intro S small f
  let pair (i : V × V) := rankPairMenu i.1 i.2
  have step {P Q : Finset (Equiv.Perm V)} (eq : SameRankMenuPatterns t P Q)
      (h : ∃ r ∈ P, ∀ i ∈ S, rankComparisonBit r i = f i) :
      ∃ r ∈ Q, ∀ i ∈ S, rankComparisonBit r i = f i := by
    obtain ⟨r,hr,fit⟩ := h
    obtain ⟨q,hq,answers⟩ := (eq (S.image pair) (card_image_le.trans small)
      (rankMenuChoice r)).mp ⟨r,hr, fun _ _ => rfl⟩
    refine ⟨q,hq,fun i hi => ?_⟩
    rw [← fit i hi, rankComparisonBit, rankComparisonBit, decide_eq_decide,
      ← rankMenuChoice_pair_eq_right_iff, ← rankMenuChoice_pair_eq_right_iff]
    rw [show rankMenuChoice q (rankPairMenu i.1 i.2) =
      rankMenuChoice r (rankPairMenu i.1 i.2) from answers _ (mem_image_of_mem pair hi)]
  exact ⟨step same, step (fun U hu g => (same U hu g).symm)⟩

/-- Positive probability of a joint answer is equivalent to its occurrence
on the support of a nonnegative law. -/
theorem SameRankReports.menuPatterns [Fintype V] {p q : Equiv.Perm V → ℝ}
    (same : SameRankReports t p q) (hp : ∀ r, 0 ≤ p r) (hq : ∀ r, 0 ≤ q r) :
    SameRankMenuPatterns t (univ.filter fun r => 0 < p r) (univ.filter fun r => 0 < q r) := by
  intro S small f
  let req := S.image (fun i => (i, f i))
  have occurs (w : Equiv.Perm V → ℝ) (nn : ∀ r, 0 ≤ w r) :
      (∃ r ∈ univ.filter (fun r => 0 < w r), ∀ i ∈ S, rankMenuChoice r i = f i) ↔
      0 < eventMass w (simultaneousRankWinners ↑req) := by
    rw [eventMass_eq_sum_filter]
    constructor
    · rintro ⟨r,hr,fit⟩
      refine sum_pos' (fun u _ => nn u) ⟨r,mem_filter.mpr ⟨mem_univ r,?_⟩,(mem_filter.mp hr).2⟩
      intro i v hv
      obtain ⟨j,hj,h⟩ := mem_image.mp hv
      cases h
      exact fit i hj
    · intro pos
      by_contra empty
      apply pos.not_ge
      apply sum_nonpos
      intro r mem
      apply not_lt.mp
      exact fun hr => empty ⟨r,mem_filter.mpr ⟨mem_univ r,hr⟩,
        fun i hi => (mem_filter.mp mem).2 i (f i) (mem_image_of_mem (fun j => (j,f j)) hi)⟩
  rw [occurs p hp, occurs q hq, same req (card_image_le.trans small)]

/-- At the one-sided support threshold, parity gives disjoint populations with
matching sets of all joint menu answers. -/
theorem greedyRankWeakExampleParity : GreedyRankWeakExampleParity := by
  intro t
  obtain ⟨p,q,hp,hq,reports,gap,sizeP,sizeQ,_⟩ := greedyRankIdentifySupportSharp t
  have ne : p ≠ q := by
    intro h
    rw [h,totalVariation_self] at gap
    norm_num at gap
  let P := univ.filter fun r => 0 < p r
  let Q := univ.filter fun r => 0 < q r
  have full (p q : Ballot (Fin (t+1)) → ℝ) (nq : ∀ r, 0 ≤ q r)
      (size : (univ.filter fun r => 0 < p r).card = 2^t)
      (lower : 2^t ≤ (univ.filter fun r => q r < p r).card) :
      (univ.filter fun r => q r < p r) = (univ.filter fun r => 0 < p r) :=
    eq_of_subset_of_card_le (fun r hr =>
      mem_filter.mpr ⟨mem_univ r, lt_of_le_of_lt (nq r) (mem_filter.mp hr).2⟩) (size.le.trans lower)
  have lower := greedyRankIdentifySupport t p q reports ne
  have dis : Disjoint P Q := by
    unfold P Q
    rw [← full p q hq.1 sizeP lower.1, ← full q p hp.1 sizeQ lower.2]
    exact disjoint_left.mpr fun r hr hs => (mem_filter.mp hr).2.not_ge (mem_filter.mp hs).2.le
  have diff : P ≠ Q := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < P.card by unfold P; rw [sizeP]; positivity)
    exact fun h => disjoint_left.mp dis hr (h ▸ hr)
  have same := reports.menuPatterns hp.1 hq.1
  exact ⟨P,Q,sizeP,sizeQ,dis,diff,same,same.comparisons⟩

end RankingsWithoutFrequencies.Foundations.Choice
