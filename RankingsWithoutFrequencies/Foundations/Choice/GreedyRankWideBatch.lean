module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideTasks
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGaps

@[expose] public section

/-! # Cost of the successive common-list, pivot, and sorting stages -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V] {t k b y d : ℕ}
    {W : Set (Finset (Equiv.Perm V))} {A : Finset (Equiv.Perm V)}
    {P : Finset V} {L : Finset (V × V)}

theorem wideBatch_len (ht : 0 < t) (n : ℕ) : k*n ≤ (k*n ⌈/⌉ t)*t := by
  rw [Nat.mul_comm _ t]
  exact (ceilDiv_le_iff_le_mul ht).mp le_rfl

/-- After the pivot comparisons, it suffices to read one union of
large-gap pairs over any representative population. Every possible
permutation has the same gaps as some member of that representative. -/
theorem SmallGapSort.after_pivots (sort : SmallGapSort V b y d)
    (ht : 0 < t) (cap : k ≤ t) (ha : A ∈ W)
    (known : ∀ B ∈ W, B.card ≤ k ∧
      profiles rankComparisonBit L B = profiles rankComparisonBit L A)
    (pivot : P ×ˢ univ ⊆ L)
    (few : ∀ r ∈ A, (largeGapPairs r P b).card ≤ 64*Fintype.card V) :
    Solves rankComparisonBit W (fun B out => out = B) t
      (1913 * (64 * (k * Fintype.card V ⌈/⌉ t)) +
        1913 * (k*(Fintype.card V*y) ⌈/⌉ t) * d) := by
  let _ : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
  let Z := A.biUnion fun r => largeGapPairs r P b
  have len : Z.card ≤ 64 * (k * Fintype.card V ⌈/⌉ t) * t := by
    calc
      Z.card ≤ ∑ r ∈ A, (largeGapPairs r P b).card := card_biUnion_le
      _ ≤ ∑ _r ∈ A, 64*Fintype.card V := sum_le_sum few
      _ = A.card * (64*Fintype.card V) := by simp
      _ ≤ k * (64*Fintype.card V) := Nat.mul_le_mul_right _ (known A ha).1
      _ = 64 * (k*Fintype.card V) := by ring
      _ ≤ _ := by rw [Nat.mul_assoc 64 _ t]; exact Nat.mul_le_mul_left _ (wideBatch_len ht _)
  have covered (x) (hx : x ∈ possible W) : largeGapPairs x P b ⊆ L ∪ Z := by
    have mem := member_profile (w := rankComparisonBit) (L := L) (A := A) (W := W)
      (fun B hb => (known B hb).2) x hx
    obtain ⟨r,hr,eq⟩ := mem_image.mp mem
    rw [largeGapPairs_congr pivot eq.symm]
    exact fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨r,hr,h⟩)
  have jobs := sort.identifies (pivot.trans subset_union_left) covered
  refine profile_follow ht cap known Z _ _ len ?_
  intro B hb
  exact weakJoinParallelTransfer _ t k _ d _ _ B (possible W) ht cap ⟨hb,rfl⟩
    (fun C hc => ⟨(known C hc.1).1,fun _ hx => ⟨C,hc.1,hx⟩,hc.2⟩) jobs

/-- After the first list, one common pivot set works for every
remaining population, even if the first profiles have multiplicities. -/
theorem SmallGapSort.after_lists (sort : SmallGapSort V b y d)
    (ht : 0 < t) (cap : k ≤ t)
    (known : ∀ B ∈ W, B.card ≤ k ∧
      profiles rankComparisonBit L B = profiles rankComparisonBit L A)
    (count : P.card ≤ 2*k)
    (few : ∀ r, (∃ a ∈ A, code rankComparisonBit L a = code rankComparisonBit L r) →
      (∑ G ∈ pivotGaps r P with 2*b^3 ≤ G.card, G.card^2) ≤ 64*Fintype.card V) :
    Solves rankComparisonBit W (fun B out => out = B) t
      (1913 * (2 * (k * Fintype.card V ⌈/⌉ t)) +
        (1913 * (64 * (k * Fintype.card V ⌈/⌉ t)) +
          1913 * (k*(Fintype.card V*y) ⌈/⌉ t) * d)) := by
  let _ : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
  have len : (P ×ˢ (univ : Finset V)).card ≤ 2 * (k * Fintype.card V ⌈/⌉ t) * t := by
    rw [card_product, card_univ, Nat.mul_assoc 2 _ t]
    exact (Nat.mul_le_mul_right _ count).trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (wideBatch_len ht _))
  refine profile_follow ht cap known (P ×ˢ univ) _ _ len ?_
  intro B hb
  refine sort.after_pivots ht cap (A := B) ⟨hb,rfl⟩
    (fun C hc => ⟨(known C hc.1).1,hc.2⟩) subset_union_right ?_
  intro r hr
  apply largeGapPairs_card
  apply few
  apply mem_image.mp
  change code rankComparisonBit L r ∈ profiles rankComparisonBit L A
  rw [← (known B hb).2]
  exact mem_image_of_mem _ hr

end WeakJoin

open WeakJoin

/-- A common pivot guarantee and the single-ranking small-set sorting
guarantee suffice for a weak query tree, with a fully explicit budget. -/
theorem greedyRankWideBatchOfPivots {V : Type*} [Fintype V] [LinearOrder V]
    (pivots : GreedyRankPivotGaps V) : GreedyRankWideBatch V := by
  intro k b t y d hk kn hb cover cap sort
  let _ : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
  have ht := hk.trans_le cap
  obtain ⟨L,len,plan⟩ := pivots k b hk kn hb cover
  have len' : L.card ≤ (k*Fintype.card V ⌈/⌉ t)*t :=
    len.trans (by rw [Nat.mul_comm (Fintype.card V)]; exact wideBatch_len ht _)
  let r := Equiv.refl V
  let W := {A : Finset (Equiv.Perm V) | A.Nonempty ∧ A.card ≤ k}
  have prior (A) (ha : A ∈ W) : A.card ≤ k ∧
      profiles rankComparisonBit (∅ : Finset (V × V)) A =
        profiles rankComparisonBit ∅ {r} := by
    refine ⟨ha.2,?_⟩
    obtain ⟨x,hx⟩ := ha.1
    have same (u v : ↥(∅ : Finset (V × V)) → Bool) : u = v :=
      funext fun i => (notMem_empty _ i.2).elim
    ext u
    exact ⟨fun _ => mem_image.mpr ⟨r,mem_singleton_self _,same _ _⟩,
      fun _ => mem_image.mpr ⟨x,hx,same _ _⟩⟩
  let h := k*Fintype.card V ⌈/⌉ t
  have budget : wideBatchBudget (Fintype.card V) k t y d =
      1913*h + (1913*(2*h) +
        (1913*(64*h) + 1913*(k*(Fintype.card V*y) ⌈/⌉ t)*d)) := by
    unfold wideBatchBudget h
    ring
  rw [budget]
  refine profile_follow ht cap prior L _ _ len' ?_
  intro B hb
  rw [empty_union]
  obtain ⟨P,count,few⟩ := plan B hb.2
  exact sort.after_lists ht cap (A := B) (fun C hc => ⟨hc.1.2,hc.2⟩) count few

/-- The common pivot theorem discharges the geometric part of the
wide-query strategy, leaving only sorting on single short gaps. -/
theorem greedyRankWideBatch (V : Type*) [Fintype V] [LinearOrder V] : GreedyRankWideBatch V :=
  greedyRankWideBatchOfPivots (greedyRankPivotGaps V)

end RankingsWithoutFrequencies.Foundations.Choice
