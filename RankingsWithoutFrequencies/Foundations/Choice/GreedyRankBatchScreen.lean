module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchPack
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchWitness

/-! # A bounded second round certifies light words -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

variable {m t : ℕ} {w : X → I → Bool} {g : I → Bool}
    {A B : Finset X} {S E Y : Finset I}

/-- One weak reply certifies the occurrence of a word if it includes
the batch and all the tests needed for that particular word. -/
theorem transfer {H : (↥Y → Bool) → Finset I} {y : ↥Y → Bool}
    (sub : H y ⊆ E) (vis : ∀ x ∈ B,
      passes w g E x ↔ passes w g (H (code w Y x)) x)
    (batch : Y ⊆ S) (cert : H y ⊆ S) (eq : reply w A S = reply w B S)
    (hit : occurs w g E Y A y) : occurs w g E Y B y := by
  obtain ⟨x, hx, pass, word⟩ := hit
  obtain ⟨z, hz, matchz⟩ := match_word eq hx
  have zy : code w Y z = y :=
    (show code w Y z = code w Y x from funext fun i => matchz i.1 (batch i.2)).trans word
  refine ⟨z, hz, (vis z hz).mpr ?_, zy⟩
  rw [zy]
  exact fun i hi => (matchz i (cert hi)).trans (pass i (sub hi))

/-- Light words can be covered with one bin per query, leaving at least
two queries in the same budget for every heavy word. -/
theorem light_queries (H : (↥Y → Bool) → Finset I) (hm : 0 < m)
    (ht : 2 ≤ t) (hy : Y.card ≤ t/2) (cost : ∑ y, (H y).card ≤ m * (2*t)) :
    ∃ P : Finset (Finset I), P.card + 2 * (heavy H (t-t/2)).card ≤ 8*m ∧
      (∀ S ∈ P, S.card ≤ t) ∧
      ∀ y, (H y).card ≤ t-t/2 → ∃ S ∈ P, Y ⊆ S ∧ H y ⊆ S := by
  let a := t-t/2
  let U := univ.filter fun y => (H y).card ≤ a
  let V := heavy H a
  let c := fun y => (H y).card
  have split : (∑ y ∈ U, c y) + ∑ y ∈ V, c y = ∑ y, c y :=
    sum_filter_add_sum_filter_not _ (fun y => c y ≤ a) c
  have mass : ∑ y, c y ≤ 4*m*a := by
    refine cost.trans ?_
    rw [show 4*m*a = m*(4*a) from by ring]
    exact Nat.mul_le_mul_left _ (by unfold a; omega)
  have charge : V.card * (a+1) ≤ ∑ y ∈ V, c y := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y hy => lt_of_not_ge (mem_filter.mp hy).2)
  rw [Nat.mul_succ] at charge
  have few : V.card < 4*m := by
    by_contra! ge
    have grow := Nat.mul_le_mul_right a ge
    omega
  let b := 8*m - 2*V.card
  have room : 2 * ∑ y ∈ U, c y ≤ b*a := by
    have capacity : b*a + 2*(V.card*a) = 2*(4*m*a) := by
      rw [← mul_assoc 2 V.card, ← add_mul, show b + 2*V.card = 8*m from by unfold b; omega]
      ring
    omega
  obtain ⟨f, fit⟩ := pack U c (show 0 < b from by unfold b; omega)
    (fun y hy => (mem_filter.mp hy).2) room
  let bin (i : Fin b) := U.filter fun y => f y = i
  let query (i : Fin b) := Y ∪ (bin i).biUnion H
  refine ⟨univ.image query, ?_, ?_, ?_⟩
  · have h : (univ.image query).card ≤ b := card_image_le.trans_eq (by simp)
    change (univ.image query).card + 2*V.card ≤ _
    unfold b at h
    omega
  · intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    have bound : ((bin i).biUnion H).card ≤ a := card_biUnion_le.trans (fit i)
    exact (card_union_le _ _).trans (by unfold a at bound; omega)
  · intro y light
    refine ⟨query (f y), mem_image_of_mem _ (mem_univ _), subset_union_left, ?_⟩
    have mem : y ∈ bin (f y) := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, light⟩, rfl⟩
    exact fun i hi => mem_union_right _ (mem_biUnion.mpr ⟨y, mem, hi⟩)

end WeakBatch

open WeakBatch

/-- Compress a long conjunction by first violations, then check all
light words at once in a second round. -/
theorem weakBatchScreen (X I : Type*) : WeakBatchScreen X I := by
  intro w g m t E Y hm ht he hy
  obtain ⟨D, fit, cover⟩ := blocks E he
  let Q := univ.image (fun j => Y ∪ D j)
  refine ⟨Q, card_image_le.trans_eq (by simp), ?_, ?_⟩
  · intro S hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp hs
    have bound := (fit j).2
    exact (card_union_le _ _).trans (by omega)
  intro A
  let H := marks w g D Y A
  have sub (y) : H y ⊆ E := marks_subset (fun j => (fit j).1) y
  have vis (B) (h : Agree w Q A B) : ∀ x ∈ B,
      passes w g E x ↔ passes w g (H (code w Y x)) x := by
    have same : H = marks w g D Y B :=
      marks_eq fun j => h _ (mem_image_of_mem _ (mem_univ j))
    rw [same]
    exact fun _ hx => passes_marks (fun j => (fit j).1) cover hx
  refine ⟨H, sub, marks_cost, vis, ?_⟩
  intro ha
  obtain ⟨P, budget, legal, allLight⟩ :=
    light_queries H hm ht hy (marks_cost.trans (Nat.mul_le_mul_left m ha))
  refine ⟨P, budget, legal, ?_⟩
  intro B C hb hc agree y light
  obtain ⟨S, hs, batch, cert⟩ := allLight y light
  exact ⟨transfer (sub y) (vis C hc) batch cert (agree S hs),
    transfer (sub y) (vis B hb) batch cert (agree S hs).symm⟩

end RankingsWithoutFrequencies.Foundations.Choice
