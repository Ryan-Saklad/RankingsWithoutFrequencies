module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefixBudget
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallBit
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWitnessSum

@[expose] public section

/-! # Recording all extensions of one isolated profile -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {L T : Finset I} {s t : ℕ}

/-- Restrict a profile to a smaller coordinate set. -/
def restrictProfile (sub : L ⊆ T) (x : ↥T → Bool) : ↥L → Bool :=
  fun i => x ⟨i.1,sub i.2⟩

/-- A selector and the outstanding coordinates together determine the
entire fibre of an old word. The query works even if that word is absent. -/
theorem Testable.read_all (w : X → I → Bool) (sub : L ⊆ T)
    {H : Finset (↥L → Bool)} {x : ↥L → Bool}
    (test : Testable H x s) (width : s + (T \ L).card ≤ t) :
    ∃ S : Finset I, S.card ≤ t ∧ ∀ A B, profiles w L A ⊆ H → profiles w L B ⊆ H →
      reply w A S = reply w B S →
        (profiles w T A).filter (fun z => restrictProfile sub z = x) =
        (profiles w T B).filter (fun z => restrictProfile sub z = x) := by
  obtain ⟨D,cost,sep⟩ := test
  let S := D.image Subtype.val ∪ (T \ L)
  have len : S.card ≤ t := (card_union_le _ _).trans
    ((Nat.add_le_add_right (card_image_le.trans cost) _).trans width)
  have transfer (A B) (cap : profiles w L B ⊆ H) (eq : reply w A S = reply w B S) :
      (profiles w T A).filter (fun z => restrictProfile sub z = x) ⊆
      (profiles w T B).filter (fun z => restrictProfile sub z = x) := by
    intro z hz
    obtain ⟨ha,hx⟩ := mem_filter.mp hz
    obtain ⟨a,aa,rfl⟩ := mem_image.mp ha
    obtain ⟨b,bb,fit⟩ := match_word eq aa
    have good : code w L b = x := sep _ (cap (mem_image_of_mem _ bb)) fun j hj =>
      (fit j.1 (mem_union_left _ (mem_image_of_mem _ hj))).trans (congrFun hx j)
    refine mem_filter.mpr ⟨mem_image.mpr ⟨b,bb,?_⟩,hx⟩
    funext i
    by_cases old : i.1 ∈ L
    · exact congrFun (good.trans hx.symm) ⟨i.1,old⟩
    · exact fit _ (mem_union_right _ (mem_sdiff.mpr ⟨i.2,old⟩))
  exact ⟨S,len,fun A B ha hb eq => Subset.antisymm
    (transfer A B hb eq) (transfer B A ha eq.symm)⟩

/-- Any solution for full profiles may discard optional words that
overlap the certified list or cannot extend an old candidate. -/
theorem track_outputs {w : X → I → Bool} {W : Set (Finset X)}
    {k n : ℕ} {prior : Finset (↥L → Bool)}
    (c : ℕ → ℕ) (mono : Monotone c) (ok : ∀ A ∈ W, profiles w L A ⊆ prior)
    (plan : SolvesWithReserve w W (fun A => Covers (profiles w T A) k)
      t n (fun p => c p.2.card)) :
    SolvesWithReserve w W (fun A p => Covers (profiles w T A) k p ∧ Tracks w prior p)
      t n (fun p => c p.2.card) := by
  let valid (v : ↥T → Bool) := ∃ x, code w L x ∈ prior ∧ code w T x = v
  let clean (p : Lists T) : Lists T := (p.1, (p.2 \ p.1).filter valid)
  have cost (p : Lists T) : (clean p).2.card ≤ p.2.card :=
    card_le_card ((filter_subset _ _).trans sdiff_subset)
  refine plan.postprocess clean (fun p => mono (cost p)) ?_
  intro A ha p hp
  have trueWord (v) (hv : v ∈ profiles w T A) : valid v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,ok A ha (mem_image_of_mem _ hx),rfl⟩
  refine ⟨⟨hp.1,?_,(cost p).trans hp.2.2⟩,?_,?_⟩
  · intro v hv
    by_cases hit : v ∈ p.1
    · exact mem_union_left _ hit
    have opt := (mem_union.mp (hp.2.1 hv)).resolve_left hit
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨opt,hit⟩,trueWord v hv⟩)
  · exact disjoint_left.mpr fun _ hit h => (mem_sdiff.mp (mem_filter.mp h).1).2 hit
  · intro v hv
    exact (mem_union.mp hv).elim (fun h => trueWord v (hp.1 h)) (fun h => (mem_filter.mp h).2)

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
