module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallPrune

/-! # Reading one new coordinate of every old profile -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {L : Finset I} {t : ℕ} {w : X → I → Bool} {H : Finset (↥L → Bool)}

/-- Forget the new coordinate. This works also when the test is repeated. -/
def forget (L : Finset I) (i : I) (v : ↥(insert i L) → Bool) : ↥L → Bool :=
  fun j => v ⟨j.1, mem_insert_of_mem j.2⟩

theorem added_eq {i : I} {u v : ↥(insert i L) → Bool}
    (old : forget L i u = forget L i v)
    (bit : u ⟨i, mem_insert_self _ _⟩ = v ⟨i, mem_insert_self _ _⟩) : u = v := by
  funext j
  obtain ⟨j, hj⟩ := j
  rcases mem_insert.mp hj with rfl | mem
  · exact bit
  · exact congrFun old ⟨j, mem⟩

/-- At most two new words can extend any single old candidate. -/
theorem added_card (H : Finset (↥L → Bool)) (i : I) :
    (univ.filter fun v => forget L i v ∈ H).card ≤ 2*H.card := by
  let f (v : ↥(insert i L) → Bool) := (forget L i v, v ⟨i, mem_insert_self _ _⟩)
  have count : (H ×ˢ (univ : Finset Bool)).card = 2*H.card := by simp [Nat.mul_comm]
  refine le_trans ?_ count.le
  apply card_le_card_of_injOn f
  · exact fun v hv => mem_product.mpr ⟨(mem_filter.mp hv).2, mem_univ _⟩
  · exact fun _ _ _ _ h => added_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Use one query per easy old word. Every new word above an easy
profile is identified exactly throughout the resulting transcript class. -/
theorem easy_queries (w : X → I → Bool) (pos : 0 < t) (H : Finset (↥L → Bool)) (i : I) :
    ∃ Q : Finset (Finset I), Q.card ≤ (H.filter fun y => Testable H y (t-1)).card ∧
      (∀ S ∈ Q, S.card ≤ t) ∧ ∀ A B, profiles w L B ⊆ H → Agree w Q A B →
        ∀ v ∈ profiles w (insert i L) A, forget L i v ∈ H →
          Testable H (forget L i v) (t-1) → v ∈ profiles w (insert i L) B := by
  have select (y : ↥L → Bool) : ∃ R : Finset ↥L, R.card ≤ t-1 ∧
      (Testable H y (t-1) → ∀ z ∈ H, (∀ j ∈ R, z j = y j) → z = y) := by
    by_cases h : Testable H y (t-1)
    · obtain ⟨R, len, sep⟩ := h
      exact ⟨R, len, fun _ => sep⟩
    · exact ⟨∅, by simp, fun yes => (h yes).elim⟩
  choose R len sep using select
  let Q (y) := insert i ((R y).image Subtype.val)
  refine ⟨(H.filter fun y => Testable H y (t-1)).image Q, card_image_le, ?_, ?_⟩
  · intro S hs
    obtain ⟨y, _, rfl⟩ := mem_image.mp hs
    exact (card_insert_le _ _).trans (Nat.succ_le_of_lt
      (lt_of_le_of_lt (card_image_le.trans (len y)) (by omega)))
  intro A B sub agree v hv old easy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  let y := code w L x
  have eq := agree (Q y) (mem_image_of_mem _ (mem_filter.mpr ⟨old, easy⟩))
  obtain ⟨z, hz, same⟩ := match_word eq hx
  have matchOld : code w L z = y :=
    sep y easy _ (sub (mem_image_of_mem _ hz)) fun j hj =>
      same j.1 (mem_insert_of_mem (mem_image_of_mem _ hj))
  exact mem_image.mpr ⟨z, hz, added_eq matchOld (same i (mem_insert_self _ _))⟩

end WeakJoin

open WeakJoin

/-- Each easy candidate is handled in one query. A hard candidate saves
that query and contributes at most two possible extensions. When two
are hard the final tolerance is one, so the net excess is at most one. -/
theorem weakJoinAppendBit {X I : Type*} : WeakJoinAppendBit X I := by
  intro w t k L H i width size
  let F := H.filter fun y => ¬ Testable H y (t-1)
  let G := univ.filter fun v => forget L i v ∈ F
  have pair := old_hard (F := F) width size (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  have count : G.card ≤ 2*F.card := added_card F i
  obtain ⟨Q, cost, fit, transfer⟩ := easy_queries w width.1 H i
  have split : (H.filter fun y => Testable H y (t-1)).card + F.card = H.card :=
    card_filter_add_card_filter_not _
  have pos := width.1
  have cap := width.2.1
  have boundary := width.2.2
  have one : k < 2*t → F.card ≤ 1 := pair.2.1
  have few : F.card ≤ 2 := pair.1
  have enough : G.card ≤ (k+1-Q.card) + tolerance t k := by
    unfold tolerance
    split <;> omega
  apply Solves.round Q fit (k := k+1-Q.card) (by omega)
  intro A ha
  let certified := (profiles w (insert i L) A).filter fun v => Testable H (forget L i v) (t-1)
  refine prune_excess cap (H := certified) (fun _ h => h.1.1) (by omega) enough ?_
  rintro B ⟨hb, eq⟩
  have old (C : Finset X) (hc : profiles w L C ⊆ H)
      (v) (hv : v ∈ profiles w (insert i L) C) : forget L i v ∈ H := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact hc (mem_image_of_mem _ hx)
  constructor
  · intro v hv
    obtain ⟨hit, easy⟩ := mem_filter.mp hv
    exact transfer A B hb.2 eq v hit (old A ha.2 v hit) easy
  intro v hv
  have prior := old B hb.2 v hv
  by_cases easy : Testable H (forget L i v) (t-1)
  · exact mem_union_left _ (mem_filter.mpr
      ⟨transfer B A ha.2 (fun S hs => (eq S hs).symm) v hv prior easy, easy⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, mem_filter.mpr ⟨prior, easy⟩⟩)

end RankingsWithoutFrequencies.Foundations.Choice
