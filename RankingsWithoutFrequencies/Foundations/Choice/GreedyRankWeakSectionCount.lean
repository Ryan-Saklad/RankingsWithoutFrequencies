module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakSections
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartial
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Counting common words by tests that isolate private words

Every incidence with a selected test receives weight inversely
proportional to the number of such tests hit by the word. The
contribution of a word to the sum is therefore at most one.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical symmDiff

namespace WeakSections

variable {I X : Type*} [DecidableEq I]

/-- The weight paid by each index is determined by its own section.
Summing the lower bounds counts each nonempty support once. -/
theorem incidence_bound (J : Finset I) (Z : Finset X) (S : X → Finset I)
    (sub : ∀ z ∈ Z, S z ⊆ J)
    (many : ∀ i ∈ J, ∀ U ⊆ J.erase i,
      U.card ≤ ((Z.filter fun z => i ∈ S z).filter fun z => (S z).erase i ⊆ U).card + 1) :
    J.card * (3*(J.card-1)) ≤ 6*Z.card + 4*J.card := by
  let f := fun (i : I) (z : X) => if i ∈ S z then (6 : ℚ)/(S z).card else 0
  have idx (i : I) (hi : i ∈ J) :
      3*((J.card-1 : ℕ) : ℚ) ≤ (∑ z ∈ Z, f i z) + 4 := by
    have b := section_bound (J.erase i) (Z.filter fun z => i ∈ S z) (fun z => (S z).erase i)
      (fun z hz => erase_subset_erase _ (sub z (mem_filter.mp hz).1)) (many i hi)
    rw [card_erase_of_mem hi] at b
    refine b.trans_eq ?_
    unfold f
    rw [← sum_filter]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, card_erase_add_one (mem_filter.mp hz).2]
  have row (z : X) (hz : z ∈ Z) : (∑ i ∈ J, f i z) ≤ 6 := by
    have filt : (J.filter fun i => i ∈ S z) = S z := by
      ext i
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub z hz h,h⟩⟩
    unfold f
    rw [← sum_filter,filt,sum_const,nsmul_eq_mul]
    by_cases e : (S z).card = 0
    · simp [e]
    · have ne : ((S z).card : ℚ) ≠ 0 := by exact_mod_cast e
      field_simp
      exact le_rfl
  have bound := sum_le_sum idx
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at bound
  have total := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at total
  have le : (J.card : ℚ) * (3*((J.card-1 : ℕ) : ℚ)) ≤ 6*Z.card + 4*(J.card : ℚ) := by
    linarith only [bound,total]
  exact_mod_cast le

end WeakSections

namespace SameWeakPatterns

variable {X I : Type*} {w : X → I → Bool} {A B : Finset X} {t : ℕ}

/-- Fixing a pattern on K tests preserves agreement on any remaining
width whose sum with |K| fits the budget. -/
theorem fixed_pattern (h : SameWeakPatterns w t A B) (K : Finset I) (g : I → Bool)
    {d : ℕ} (fit : K.card + d ≤ t) :
    SameWeakPatterns w d (A.filter (passes w g K)) (B.filter (passes w g K)) := by
  intro L len f
  have both := h (K ∪ L) ((card_union_le _ _).trans
    ((Nat.add_le_add_left len _).trans fit))
  constructor
  · rintro ⟨x,hx,agree⟩
    obtain ⟨ha,hit⟩ := mem_filter.mp hx
    obtain ⟨y,hy,eq⟩ := (both (w x)).mp ⟨x,ha,fun _ _ => rfl⟩
    exact ⟨y,mem_filter.mpr ⟨hy,fun i hi => (eq i (mem_union_left _ hi)).trans (hit i hi)⟩,
      fun i hi => (eq i (mem_union_right _ hi)).trans (agree i hi)⟩
  · rintro ⟨x,hx,agree⟩
    obtain ⟨hb,hit⟩ := mem_filter.mp hx
    obtain ⟨y,hy,eq⟩ := (both (w x)).mpr ⟨x,hb,fun _ _ => rfl⟩
    exact ⟨y,mem_filter.mpr ⟨hy,fun i hi => (eq i (mem_union_left _ hi)).trans (hit i hi)⟩,
      fun i hi => (eq i (mem_union_right _ hi)).trans (agree i hi)⟩

variable [DecidableEq X]

/-- If a pattern contains just one private word, the common words
matching it outnumber the remaining query width. -/
theorem isolated_cell (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (K : Finset I) {x : X} (hx : x ∈ A ∆ B)
    (alone : ∀ z ∈ A ∆ B, passes w (w x) K z → z = x)
    {d : ℕ} (fit : K.card + d ≤ t) :
    d < ((A ∩ B).filter (passes w (w x) K)).card := by
  have same := h.fixed_pattern K (w x) fit
  have yes : passes w (w x) K x := fun _ _ => rfl
  rcases mem_symmDiff.mp hx with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · refine (same.card_gt_of_missing sep (mem_filter.mpr ⟨ha,yes⟩)
      (fun e => hb (mem_filter.mp e).1)).trans_le (card_le_card ?_)
    intro z hz
    obtain ⟨bz,hit⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,bz⟩,hit⟩
    by_contra az
    exact hb (alone z (mem_symmDiff.mpr (.inr ⟨bz,az⟩)) hit ▸ bz)
  · refine (same.symm.card_gt_of_missing sep (mem_filter.mpr ⟨hb,yes⟩)
      (fun e => ha (mem_filter.mp e).1)).trans_le (card_le_card ?_)
    intro z hz
    obtain ⟨az,hit⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨az,?_⟩,hit⟩
    by_contra bz
    exact ha (alone z (mem_symmDiff.mpr (.inl ⟨az,bz⟩)) hit ▸ az)

/-- The overlap bound when t+2 tests each single out a different private
word. Other tests can distinguish common words with identical supports
on these t+2 coordinates. -/
theorem isolated_count (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (J : Finset X) (size : J.card = t+2) (sub : J ⊆ A ∆ B) (f : X → I)
    (sing : ∀ x ∈ J, ∀ z ∈ A ∆ B, w z (f x) = w x (f x) → z = x) :
    J.card * (3*(J.card-1)) ≤ 6*(A ∩ B).card + 4*J.card := by
  let S := fun z : X => J.filter fun x => w z (f x) = w x (f x)
  refine WeakSections.incidence_bound J (A ∩ B) S (fun z _ => filter_subset _ _) ?_
  intro x hx U hu
  by_cases small : U.card ≤ 1
  · omega
  let K := (J \ U).image f
  have fit : K.card + (U.card-2) ≤ t := by
    have len : K.card ≤ (J \ U).card := card_image_le
    have := card_sdiff_add_card_eq_card (hu.trans (erase_subset x J))
    omega
  have agree (z : X) (hit : passes w (w x) K z) : x ∈ S z := by
    have out : x ∉ U := fun e => notMem_erase x J (hu e)
    exact mem_filter.mpr ⟨hx,hit _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,out⟩))⟩
  have alone : ∀ z ∈ A ∆ B, passes w (w x) K z → z = x :=
    fun z hz hit => sing x hx z hz (mem_filter.mp (agree z hit)).2
  have bd := h.isolated_cell sep K (sub hx) alone fit
  refine (show U.card ≤ ((A ∩ B).filter (passes w (w x) K)).card + 1 by omega).trans
    (Nat.add_le_add_right (card_le_card ?_) _)
  intro z hz
  obtain ⟨common,hit⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨common,agree z hit⟩,?_⟩
  intro y hy
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  obtain ⟨jy,eq⟩ := mem_filter.mp hy
  by_contra out
  have same := hit _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨jy,out⟩))
  exact ne (sing y jy x (sub hx) (same.symm.trans eq)).symm

end SameWeakPatterns

end RankingsWithoutFrequencies.Foundations.Choice
