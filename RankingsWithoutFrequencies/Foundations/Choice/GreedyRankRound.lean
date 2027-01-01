module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCellResolve
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefixRound

@[expose] public section

/-! # Spending a bounded number of weak queries on one batch -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

variable {X I : Type*}

namespace WeakJoin

/-- The cell procedure spends at most 1882 queries and gives at most
one candidate from each of at most 31 leaves. -/
theorem packed_profiles (w : X → I → Bool) {t k : ℕ} (L : Finset I)
    (ht : 232 ≤ t) (cap : k ≤ 2*t) (len : L.card ≤ 3*t) :
    Solves w {A | A.card ≤ k} (fun A => Covers (profiles w L A) 31) t 1882 := by
  obtain ⟨D,blocks⟩ := make_blocks len
  let P := fun _ : X => True
  have all (A : Finset X) : cell P A = A := by simp [cell, P]
  have path : PackedPath w P ∅ {A | A.card ≤ k} t := by
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    intro A ha
    change A.card ≤ k at ha
    rw [all,card_empty,Nat.zero_mul,Nat.add_zero,packing_step]
    omega
  refine resolve_packed _ blocks ht 1882 path ?_ ?_
  · intro A ha
    rw [all]
    exact cellBudget_root (by omega) (le_trans ha cap)
  intro U sub n _ settled _
  obtain ⟨p,hp⟩ := settled
  refine Solves.constant p ?_
  intro A ha
  have h := hp A ha
  rw [all] at h
  exact ⟨h.1,h.2.1,h.2.2.trans (packing_slots (le_trans (sub ha) cap))⟩

end WeakJoin

/-- Pruning the remaining 31 candidates completes the short-list strategy. -/
theorem weakJoinShortList : WeakJoinShortList X I := by
  intro w t k L ht cap len
  refine follow (packed_profiles w L ht cap len) (fun _ h => h) (k := 31) (by decide) ?_
  intro p
  by_cases small : p.2.card ≤ 31
  case neg => exact Solves.constant (∅,∅) fun _ h => (small h.2.2.2).elim
  have plan := weakJoinTrackedPruning w t k L p.1 p.2 cap (by omega)
  obtain ⟨T,cost,ok⟩ := relax plan (show p.2.card - tolerance t k ≤ 31 by omega)
  refine ⟨T,cost,?_⟩
  rintro A ⟨ha,hp⟩
  have out := ok A ⟨ha,hp.1,hp.2.1⟩
  exact ⟨out.1,out.2.1,out.2.2.2.2⟩

/-- Compress the old list to coordinates separating its candidates, then
lift the short-list profiles and retain only realizable extensions. -/
theorem weakJoinTrackedBatch : WeakJoinTrackedBatch X I := by
  intro w t k L Y prior ht cap batch size
  obtain ⟨D,len,f,lift⟩ := compress w Y prior
  have plan := weakJoinShortList w t k D ht cap (by omega)
  refine tracked (fun _ h => h.1) (fun _ h => h.2) ?_
  refine follow plan (fun _ h => h.1) (k := 0) le_rfl ?_
  intro p
  refine Solves.constant (p.1.image f,p.2.image f) ?_
  rintro A ⟨⟨_,ha⟩,hp⟩
  have eq : (profiles w D A).image f = profiles w (L ∪ Y) A := by
    unfold profiles
    rw [image_image]
    exact image_congr fun x hx => lift x (ha (mem_image_of_mem _ hx))
  rw [← eq]
  exact hp.1.image f

/-- At every admissible width, take the cheaper of one-bit extensions
and the uniform bound obtained by batching. -/
theorem weakJoinRound : WeakJoinRound X I := by
  intro w t k L Y p width batch
  let W := {A : Finset X | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k) ∧
    Covers (profiles w L A) (tolerance t k) p}
  have size : Sizes W k t := fun _ h => ⟨h.1,h.2.1⟩
  have known : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p := fun _ h => h.2.2
  have cap := width.2.1
  have bits := read_bits width size known Y
  by_cases cheap : (k+1)*Y.card ≤ 1913
  · rw [min_eq_right cheap]
    exact tracked (fun _ h => h.1) (fun _ h => h.2.2.2.1) bits
  rw [min_eq_left (le_of_not_ge cheap)]
  have lower : 30 ≤ t := by
    by_contra! small
    have := Nat.mul_le_mul (by omega : k+1 ≤ 59) (by omega : Y.card ≤ 29)
    omega
  by_cases large : 232 ≤ t
  · by_cases live : W.Nonempty
    case neg => exact Solves.constant (∅,∅) fun A ha => (live ⟨A,ha⟩).elim
    obtain ⟨A,ha⟩ := live
    have few := (known A ha).next_size (size A ha).1 cap
    obtain ⟨T,cost,ok⟩ := weakJoinTrackedBatch w t k L Y (p.1 ∪ p.2) large cap batch few
    exact ⟨T,cost,fun B hb => ok B ⟨hb.1,hb.2.2.2.1⟩⟩
  have plan := two_half_batches lower cap (fun A h => (size A h).1) known Y batch
  exact tracked (fun _ h => h.1) (fun _ h => h.2.2.2.1)
    (relax plan (show 2*k + 4*Y.card ≤ 1913 by omega))

end RankingsWithoutFrequencies.Foundations.Choice
