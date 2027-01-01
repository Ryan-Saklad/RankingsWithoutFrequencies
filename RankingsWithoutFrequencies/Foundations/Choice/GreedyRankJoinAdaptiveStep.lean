module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinAdaptiveStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinProjection

/-! # One simultaneous step of all individual decision trees -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

open RankingsWithoutFrequencies.Foundations.Sequence

variable {w : X → I → Bool} {L : Finset I} {t k d : ℕ}
    {W : Set (Finset X)} {p : Lists L} {A : Finset X}

/-- The certified list alone suffices when all k possible slots are
occupied. Otherwise the additional word still fits in k slots. -/
theorem Covers.close_bound (h : Covers (profiles w L A) (tolerance t k) p)
    (size : A.card ≤ k) :
    profiles w L A ⊆ close k p ∧ (close k p).card ≤ k := by
  have bound : (profiles w L A).card ≤ k := card_image_le.trans size
  unfold close
  split
  case isTrue full =>
    exact ⟨(eq_of_subset_of_card_le h.1 (bound.trans full.ge)).ge, full.le⟩
  case isFalse openSlot =>
    have one : p.2.card ≤ 1 := h.2.2.trans (by unfold tolerance; split <;> omega)
    have := (card_le_card h.1).trans bound
    exact ⟨h.2.1, (card_union_le _ _).trans (by omega)⟩

/-- Individuals still possible given a class of admissible populations. -/
def possible (W : Set (Finset X)) : Set X := {x | ∃ A ∈ W, x ∈ A}

/-- A continuation tree chosen by the current profile recovers each
individual still possible within d more tests. -/
def Identifies (w : X → I → Bool) (W : Set (Finset X)) (L : Finset I)
    (T : (↥L → Bool) → QueryTree I Bool X) (d : ℕ) : Prop :=
  ∀ x ∈ possible W, (T (code w L x)).run (w x) = x ∧
    (T (code w L x)).depth (w x) ≤ d

/-- Finished profiles request nothing. Unfinished profiles request the
single next coordinate of their individual strategy. -/
def requests : QueryTree I Bool X → Finset I
  | .done _ => ∅
  | .ask i _ => {i}

/-- Consume just the first answer of an individual continuation. -/
def advance (v : I → Bool) : QueryTree I Bool X → QueryTree I Bool X
  | .done x => .done x
  | .ask i next => next (v i)

theorem advance_ok (T : QueryTree I Bool X) (x : X) (u v : I → Bool)
    (eq : ∀ i ∈ requests T, v i = u i)
    (works : T.run u = x ∧ T.depth u ≤ d+1) :
    (advance v T).run u = x ∧ (advance v T).depth u ≤ d := by
  cases T with
  | done y => exact ⟨works.1, Nat.zero_le _⟩
  | ask i next =>
    simp only [advance, eq i (mem_singleton_self _)]
    exact ⟨works.1, Nat.le_of_succ_le_succ works.2⟩

/-- Summing the root requests over the possible profiles costs at most
k distinct tests. The continuation depends only on the enlarged profile.
No injectivity on the entire domain is required. -/
theorem advance_all {T : (↥L → Bool) → QueryTree I Bool X}
    (idn : Identifies w W L T (d+1)) (prior : Finset (↥L → Bool))
    (size : prior.card ≤ k) (keep : ∀ x ∈ possible W, code w L x ∈ prior) :
    ∃ Y : Finset I, Y.card ≤ k ∧
      ∃ R : (↥(L ∪ Y) → Bool) → QueryTree I Bool X, Identifies w W (L ∪ Y) R d := by
  let Y := prior.biUnion fun y => requests (T y)
  have count : Y.card ≤ k := by
    have per (y) : (requests (T y)).card ≤ 1 := by cases T y <;> simp [requests]
    exact card_biUnion_le.trans ((sum_le_sum fun y _ => per y).trans (by simpa))
  let old (a : ↥(L ∪ Y) → Bool) (i : ↥L) := a ⟨i.1, mem_union_left _ i.2⟩
  let read (a : ↥(L ∪ Y) → Bool) (i : I) := if h : i ∈ L ∪ Y then a ⟨i, h⟩ else false
  refine ⟨Y, count, fun a => advance (read a) (T (old a)), ?_⟩
  intro x hx
  refine advance_ok (T (code w L x)) x (w x) (read (code w (L ∪ Y) x)) ?_ (idn x hx)
  intro i hi
  have mem : i ∈ L ∪ Y := mem_union_right _ (mem_biUnion.mpr ⟨_, keep x hx, hi⟩)
  unfold read
  split
  · rfl
  · contradiction

/-- Depth zero makes the present profile separating on every still
possible individual, across all compatible populations. -/
theorem Identifies.injective {T : (↥L → Bool) → QueryTree I Bool X}
    (idn : Identifies w W L T 0) : Set.InjOn (code w L) (possible W) := by
  intro x hx y hy eq
  have xok := idn x hx
  have yok := idn y hy
  rw [eq] at xok
  cases h : T (code w L y) with
  | done z =>
    rw [h] at xok yok
    exact xok.1.symm.trans yok.1
  | ask i next =>
    rw [h] at xok
    exact (Nat.not_succ_le_zero _ xok.2).elim

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
