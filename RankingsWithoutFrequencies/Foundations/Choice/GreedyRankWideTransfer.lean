module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideStep
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRoundSimulation

@[expose] public section

/-! # Simulation by exact support extensions -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

namespace WeakJoin

variable {I J X : Type*} {w : X → I → Bool} {L : Finset I} {t k m d : ℕ}
  {D E : Set X} {W : Set (Finset X)} {A : Finset X}

/-- Any two possible populations after the extension report the same
profile support on the extended list. The continuation can use an
arbitrary representative population from that class of possibilities. -/
theorem profile_follow {O : Type*} [Nonempty O] {good : Finset X → O → Prop}
    (ht : 0 < t) (cap : k ≤ t)
    (known : ∀ B ∈ W, B.card ≤ k ∧ profiles w L B = profiles w L A)
    (Y : Finset I) (n q : ℕ) (len : Y.card ≤ n*t)
    (next : ∀ B ∈ W, Solves w
      {C | C ∈ W ∧ profiles w (L ∪ Y) C = profiles w (L ∪ Y) B} good t q) :
    Solves w W good t (1913*n + q) := by
  have small : k ≤ t+1 := by omega
  have width : Admissible t k := ⟨ht,by omega,Or.inl (by omega)⟩
  have size : Sizes W k t := fun B hb => ⟨(known B hb).1,Or.inl small⟩
  let p : Lists L := (profiles w L A,∅)
  have prior (B) (hb : B ∈ W) : Covers (profiles w L B) (tolerance t k) p := by
    rw [(known B hb).2]
    exact ⟨Subset.rfl,subset_union_left,by simp [p]⟩
  have first := read_rounds width size prior Y n len
  refine follow first (fun _ h => h) (k := q)
    (Nat.add_le_add_right (Nat.mul_le_mul_right n (min_le_left _ _)) _) ?_
  intro u
  by_cases live : ∃ B ∈ W, Covers (profiles w (L ∪ Y) B) (tolerance t k) u
  case neg => exact Solves.constant (Classical.arbitrary O) fun C hc =>
    (live ⟨C,hc.1,hc.2⟩).elim
  obtain ⟨B,hb,cover⟩ := live
  obtain ⟨T,cost,ok⟩ := next B hb
  exact ⟨T,cost,fun C hc => ok C ⟨hc.1,
    (hc.2.close_eq (Or.inl small)).symm.trans (cover.close_eq (Or.inl small))⟩⟩

theorem member_profile (known : ∀ B ∈ W, profiles w L B = profiles w L A)
    (x) (hx : x ∈ possible W) : code w L x ∈ profiles w L A := by
  obtain ⟨B,hb,hx⟩ := hx
  rw [← known B hb]
  exact mem_image_of_mem _ hx

theorem ParallelIdentification.mono (jobs : ParallelIdentification J w D L m d)
    (sub : E ⊆ D) : ParallelIdentification J w E L m d := by
  intro x hx
  obtain ⟨F,c,T,total,fit,idn⟩ := jobs x (sub hx)
  exact ⟨F,c,T,total,fun y hy => fit y (sub hy),
    fun y hy ey z hz => idn y (sub hy) ey z (sub hz)⟩

end WeakJoin

open WeakJoin

/-- The simulation progresses according to compatible answers only.
The weak tree's query and depth budgets hold against all replies. -/
theorem weakJoinParallelTransfer {X I J : Type*} : WeakJoinParallelTransfer X I J := by
  intro w t k m d L W A D ht cap ha known jobs
  induction d generalizing L W A D with
  | zero =>
    refine Solves.constant A ?_
    intro B hb
    have inside : ((A ∪ B : Finset X) : Set X) ⊆ D :=
      fun _ hx => (mem_union.mp hx).elim (fun h => (known A ha).2.1 h)
        (fun h => (known B hb).2.1 h)
    exact (image_eq_image_iff_of_injOn (s := A ∪ B) (jobs.separates.mono inside)
      subset_union_left subset_union_right).mp (known B hb).2.2.symm
  | succ d ih =>
    have sub : possible W ⊆ D := by
      rintro x ⟨B,hb,hx⟩
      exact (known B hb).2.1 hx
    have cover := member_profile (w := w) (L := L) (A := A) (W := W)
      (fun B hb => (known B hb).2.2)
    obtain ⟨Y,batch,step⟩ := (jobs.mono sub).advance (A := A)
      (fun _ hx => ⟨A,ha,hx⟩) cover
    have len : Y.card ≤ (k*m ⌈/⌉ t)*t := by
      rw [Nat.mul_comm _ t]
      exact (batch.trans (Nat.mul_le_mul_right m (known A ha).1)).trans
        ((ceilDiv_le_iff_le_mul ht).mp le_rfl)
    rw [Nat.mul_succ, Nat.add_comm]
    refine profile_follow (w := w) (L := L) (A := A) ht cap
      (fun B hb => ⟨(known B hb).1,(known B hb).2.2⟩) Y _ _ len ?_
    intro B hb
    exact ih _ _ B (possible W) ⟨hb,rfl⟩
      (fun C hc => ⟨(known C hc.1).1,fun _ hx => ⟨C,hc.1,hx⟩,hc.2⟩) step

end RankingsWithoutFrequencies.Foundations.Choice
