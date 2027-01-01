module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostBudget
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostPrune
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinUniform
public import Mathlib.Data.Finset.Preimage

@[expose] public section

/-! # Repeated prefix batches followed by loss-based pruning -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

variable {X I : Type*} {w : X → I → Bool} {L : Finset I} {t k n b m : ℕ}

/-- Leave the last stage's output-dependent query allowance available
after a bounded-cost preliminary strategy. -/
theorem WeakBatch.Solves.followWithReserve {O R : Type*} {G : Finset X → O → Prop}
    {J : Finset X → R → Prop} {W : Set (Finset X)} {c : R → ℕ}
    (plan : Solves w W G t n)
    (next : ∀ o, SolvesWithReserve w {A | A ∈ W ∧ G A o} J t k c) :
    SolvesWithReserve w W J t (n+k) c := by
  obtain ⟨T,fit,ok⟩ := plan
  unfold SolvesWithReserve at next
  choose F bound good using next
  refine ⟨T.bind F,?_,?_⟩
  · intro r
    have num := bound (T.run r) r
    constructor
    · rw [QueryTree.depth_bind, QueryTree.run_bind, Nat.add_assoc]
      exact Nat.add_le_add (fit r).1 num.1
    · intro S hs
      rw [QueryTree.queries_bind] at hs
      exact (List.mem_append.mp hs).elim ((fit r).2 S) (num.2 S)
  · intro A ha
    rw [QueryTree.run_bind]
    exact good _ A ⟨ha,ok A ha⟩

/-- Carry every certified and optional prefix to the next batch. The
final optional count is included in the total budget on every transcript. -/
theorem WeakJoin.most_prefixes_budget {q : ℕ} (w : X → I → Bool) (hk : 1 ≤ k)
    (hm : 0 < m) (bt : b ≤ t) (fit : k+2*(m-1)+m.choose 2 ≤ m*(t-b+1))
    (cost : k+(m-1)+b*(m-1) ≤ q) (len : L.card ≤ b*n) :
    SolvesWithReserve w {A | A.card = k}
      (fun A p => Covers (profiles w L A) (m-1) p ∧ Disjoint p.1 p.2)
      t (q*n) (fun p => p.2.card) := by
  induction n generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.le_zero, card_eq_zero] at len
    subst L
    refine SolvesWithReserve.constant (univ, ∅) (by simp) ?_
    intro A ha
    have size : A.card = k := ha
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    refine ⟨⟨?_,fun _ _ => mem_union_left _ (mem_univ _),by simp⟩,by simp⟩
    intro u _
    refine mem_image.mpr ⟨x,hx,?_⟩
    funext i
    exact (notMem_empty _ i.2).elim
  | succ n ih =>
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (min_le_right b L.card)
    have rest : (L \ Y).card ≤ b*n := by
      rw [card_sdiff_of_subset sub, sz]
      rw [Nat.mul_succ] at len
      omega
    rw [Nat.mul_succ]
    refine (ih rest).solves.followWithReserve ?_
    intro p
    by_cases small : (p.1 ∪ p.2).card ≤ k+(m-1)
    · have plan := weakJoinPrefix w t k m b (t-b) (L \ Y) Y (p.1 ∪ p.2)
        hm (sz.le.trans (min_le_left _ _)) (Nat.sub_add_cancel bt).le (by omega)
      rw [sdiff_union_of_subset sub] at plan
      obtain ⟨T,legal,ok⟩ := plan
      refine ⟨T,fun r => ⟨(legal r).1.trans ?_, (legal r).2⟩,?_⟩
      · omega
      rintro A ⟨ha,cover,_⟩
      have size : A.card=k := ha
      have result := ok A ⟨size.le,cover.2.1⟩
      exact ⟨result.1,result.2.1⟩
    · refine SolvesWithReserve.constant (∅,∅) (by simp) ?_
      rintro A ⟨ha,cover,_⟩
      have size : A.card=k := ha
      have sure : p.1.card ≤ k := (card_le_card cover.1).trans (card_image_le.trans size.le)
      exact (small ((card_union_le _ _).trans (Nat.add_le_add sure cover.2.2))).elim

/-- A cost of three times the population size per batch suffices
when the corresponding prefix allowance fits. -/
theorem WeakJoin.most_prefixes (w : X → I → Bool) (hk : 1 ≤ k)
    (hm : 0 < m) (bt : b ≤ t) (fit : k+2*(m-1)+m.choose 2 ≤ m*(t-b+1))
    (cost : k+(m-1)+b*(m-1) ≤ 3*k) (len : L.card ≤ b*n) :
    SolvesWithReserve w {A | A.card = k}
      (fun A p => Covers (profiles w L A) (m-1) p ∧ Disjoint p.1 p.2)
      t (3*k*n) (fun p => p.2.card) :=
  most_prefixes_budget w hk hm bt fit cost len

/-- Deterministic partial recovery under arbitrary feasible batch
parameters. At the end of the list, discard unrealizable words before
spending the remaining query allowance on membership decisions. -/
theorem WeakJoin.most_with_parameters [DecidableEq X] {d q : ℕ}
    (sep : Function.Injective (code w L)) (hk : 1 ≤ k)
    (hm : 0 < m) (mt : m-1 ≤ t) (bt : b ≤ t) (fit : k+2*(m-1)+m.choose 2 ≤ m*(t-b+1))
    (cost : k+(m-1)+b*(m-1) ≤ q) (len : L.card ≤ b*n)
    (target : weakPatternRadius t k ≤ d ∨ ∀ x, ∃ S : Finset I, S.card ≤ t ∧
      ∀ y, (∀ i ∈ S, w y i = w x i) → y = x) :
    Solves w {A | A.card = k}
      (fun A (E : Finset X) => E.card = k ∧ (A \ E).card ≤ d) t (q*n) := by
  apply (most_prefixes_budget w hk hm bt fit cost len).follow
  intro p
  by_cases valid : Disjoint p.1 p.2 ∧ p.2.card ≤ m-1
  · let C := p.1.preimage (code w L) sep.injOn
    let U := p.2.preimage (code w L) sep.injOn
    have small : U.card ≤ p.2.card := by
      rw [← card_image_of_injective U sep]
      apply card_le_card
      exact image_subset_iff.mpr fun _ h => mem_preimage.mp h
    have inj : Function.Injective w := fun _ _ h => sep (funext fun i => congrFun h i.1)
    have dis : Disjoint C U := disjoint_preimage valid.1
    refine most_prune inj target dis (small.trans (valid.2.trans mt)) small ?_
    rintro A ⟨ha,cover,_⟩
    refine ⟨ha,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,h⟩ := mem_image.mp (cover.1 (mem_preimage.mp hx))
      exact (sep h) ▸ hy
    · intro x hx
      rcases mem_union.mp (cover.2.1 (mem_image_of_mem (code w L) hx)) with h | h
      · exact mem_union_left _ (mem_preimage.mpr h)
      exact mem_union_right _ (mem_preimage.mpr h)
  · exact Solves.constant ∅ fun _ h => (valid ⟨h.2.2,h.2.1.2.2⟩).elim

/-- For k at most t²/4 use batches of width ceil(t/8) and
a budget of 2k queries per batch. -/
theorem weakPatternMostTwo [DecidableEq X] : WeakPatternMostTwo X I := by
  intro w L t k d sep ht hk size target
  obtain ⟨bt,m,hm,mt,fit,cost⟩ := most_parameters_two ht hk size
  have pos : 0 < t ⌈/⌉ 8 := by rw [Nat.ceilDiv_eq_add_pred_div]; omega
  have len : L.card ≤ (t ⌈/⌉ 8) * (L.card ⌈/⌉ (t ⌈/⌉ 8)) :=
    (ceilDiv_le_iff_le_mul pos).mp le_rfl
  exact most_with_parameters sep hk hm mt bt fit cost len target

/-- The separating-list strategy also fits the 3k budget per batch. -/
theorem weakPatternMost [DecidableEq X] : WeakPatternMost X I := by
  intro w L t k d sep ht hk size target
  exact relax (weakPatternMostTwo w L t k d sep ht hk size target)
    (Nat.mul_le_mul_right _ (by omega))

end RankingsWithoutFrequencies.Foundations.Choice
