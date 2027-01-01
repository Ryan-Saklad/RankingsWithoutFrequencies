module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRoundStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefix
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinUniform

@[expose] public section

/-! # Pruning, preserving old profiles and reading two half-width batches -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

variable {X I : Type*} {w : X → I → Bool} {L T : Finset I} {k t n : ℕ}
  {W : Set (Finset X)}

namespace WeakJoin

/-- Delete any optional word that is already known or exceeds the size cap. -/
theorem Covers.trim {A : Finset X} {p : Lists T}
    (h : Covers (profiles w T A) (tolerance t k) p) (size : A.card ≤ k) :
    let q : Lists T := (p.1, close k p \ p.1)
    Covers (profiles w T A) (tolerance t k) q ∧ Disjoint q.1 q.2 ∧
      q.1 ∪ q.2 ⊆ p.1 ∪ p.2 ∧ (q.1 ∪ q.2).card ≤ k := by
  have lower : p.1 ⊆ close k p := h.1.trans (h.close_bound size).1
  have upper : close k p ⊆ p.1 ∪ p.2 := by
    unfold close
    split
    · exact subset_union_left
    · exact Subset.rfl
  have eq : p.1 ∪ (close k p \ p.1) = close k p := by
    rw [union_comm,sdiff_union_of_subset lower]
  have fewer : close k p \ p.1 ⊆ p.2 :=
    fun _ hv => (mem_union.mp (upper (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
  dsimp only
  refine ⟨⟨h.1,eq.symm ▸ (h.close_bound size).1,(card_le_card fewer).trans h.2.2⟩,
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx,?_,?_⟩
  · rw [eq]
    exact upper
  · rw [eq]
    exact (h.close_bound size).2

/-- Apply both the realization filter and size-cap simplification to a
profile strategy. -/
theorem tracked {prior : Finset (↥L → Bool)}
    (pop : ∀ A ∈ W, A.card ≤ k)
    (ok : ∀ A ∈ W, profiles w L A ⊆ prior)
    (plan : Solves w W (fun A => Covers (profiles w T A) (tolerance t k)) t n) :
    Solves w W (fun A p => Covers (profiles w T A) (tolerance t k) p ∧
      Tracks w prior p ∧ (p.1 ∪ p.2).card ≤ k) t n := by
  have clean := (track_outputs (fun _ => 0) monotone_const ok
    (SolvesWithReserve.zero_iff.mpr plan)).solves
  refine follow clean (fun _ h => h) (k := 0) le_rfl ?_
  intro p
  refine Solves.constant (p.1,close k p \ p.1) ?_
  rintro A ⟨ha,hp,hq⟩
  obtain ⟨cover,disj,sub,sz⟩ := hp.trim (pop A ha)
  exact ⟨cover,⟨disj,fun v hv => hq.2 v (sub hv)⟩,sz⟩

end WeakJoin

/-- Pruning respects all previously certified words. -/
theorem weakJoinTrackedPruning : WeakJoinTrackedPruning X I := by
  intro w t k L C U cap few
  have plan := prune_excess (w := w) (H := C) (F := U) (n := U.card - tolerance t k)
    (W := {A | A.card ≤ k ∧ C ⊆ profiles w L A ∧ profiles w L A ⊆ C ∪ U})
    cap (fun _ ha => ha.1) few (by omega) (fun _ ha => ha.2)
  refine follow plan (fun _ h => h) (k := 0) le_rfl ?_
  intro p
  let r : Lists L := (C ∪ p.1,p.2 ∩ U)
  refine Solves.constant (r.1,close k r \ r.1) ?_
  rintro A ⟨⟨size,lo,hi⟩,hp⟩
  have cover : Covers (profiles w L A) (tolerance t k) r := by
    refine ⟨union_subset lo hp.1,?_,(card_le_card inter_subset_left).trans hp.2.2⟩
    intro x hx
    by_cases hit : x ∈ C ∪ p.1
    · exact mem_union_left _ hit
    simp only [mem_union, not_or] at hit
    exact mem_union_right _ (mem_inter.mpr
      ⟨(mem_union.mp (hp.2.1 hx)).resolve_left hit.2,(mem_union.mp (hi hx)).resolve_left hit.1⟩)
  obtain ⟨covers,disj,sub,sz⟩ := cover.trim size
  exact ⟨covers,disj,subset_union_left,sub.trans (union_subset (cover.1.trans hi)
    (inter_subset_right.trans subset_union_right)),sz⟩

/-- Even optional output words of the one-bit algorithm have an old
candidate and a realizing object. -/
theorem weakJoinTrackedAppend : WeakJoinTrackedAppend X I := by
  intro w t k L prior i width few
  exact tracked (fun _ h => h.1) (fun _ h => h.2)
    (weakJoinAppendBit w t k L prior i width few)

namespace WeakJoin

/-- Five marked candidates suffice when half the width is available
to isolate them. Unused charges pay for all the final pruning queries. -/
theorem half_batch (ht : 30 ≤ t) (cap : k ≤ 2*t)
    (pop : ∀ A ∈ W, A.card ≤ k) {p : Lists L}
    (known : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    (Y : Finset I) (batch : Y.card ≤ (t+1)/2) :
    Solves w W (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k))
      t (k + Y.card*4) := by
  by_cases live : W.Nonempty
  case neg => exact Solves.constant (∅,∅) fun A ha => (live ⟨A,ha⟩).elim
  obtain ⟨A,ha⟩ := live
  have few := ((known A ha).close_bound (pop A ha)).2
  have plan := weakJoinPrefix w t k 5 Y.card (t/2) L Y (close k p)
    (by decide) le_rfl (by omega) (by rw [show Nat.choose 5 2 = 10 by decide]; omega)
  have clean : Solves w {B | B.card ≤ k ∧ profiles w L B ⊆ close k p}
      (fun B => Covers (profiles w (L ∪ Y) B) (tolerance t k))
      t ((close k p).card + Y.card*4) := by
    apply plan.follow
    intro q
    by_cases enough : q.2.card ≤ t+1
    · exact prune_excess (H := q.1) (F := q.2) cap (fun _ h => h.1.1) enough
        (Nat.le_add_right _ _) (fun _ h => ⟨h.2.1.1,h.2.1.2.1⟩)
    · exact Solves.constant (∅,∅) fun _ h =>
        (enough (h.2.1.2.2.trans (by omega))).elim
  obtain ⟨T,cost,ok⟩ := relax clean (Nat.add_le_add_right few _)
  exact ⟨T,cost,fun B hb => ok B ⟨pop B hb,((known B hb).close_bound (pop B hb)).1⟩⟩

/-- Two prefix batches cover one whole round from width 30 upwards.
The bound of 2k+4t costs at most 1848 when t is below 232. -/
theorem two_half_batches (ht : 30 ≤ t) (cap : k ≤ 2*t)
    (pop : ∀ A ∈ W, A.card ≤ k) {p : Lists L}
    (known : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    (Y : Finset I) (batch : Y.card ≤ t) :
    Solves w W (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k))
      t (2*k + 4*Y.card) := by
  obtain ⟨U,sub,len⟩ := exists_subset_card_eq (min_le_right ((t+1)/2) Y.card)
  have sz := card_sdiff_of_subset sub
  have first := half_batch ht cap pop known U (by omega)
  refine follow first (fun _ h => h) (k := k + (Y \ U).card*4) (by omega) ?_
  intro q
  have second := half_batch ht cap
    (W := {A | A ∈ W ∧ Covers (profiles w (L ∪ U) A) (tolerance t k) q})
    (fun A ha => pop A ha.1) (fun _ ha => ha.2) (Y \ U) (by omega)
  rw [union_assoc, union_comm U, sdiff_union_of_subset sub] at second
  exact second

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
