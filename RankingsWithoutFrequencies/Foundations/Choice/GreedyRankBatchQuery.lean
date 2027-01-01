module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTreeLemmas

/-! # Realizing transcript classes by an adaptive query tree -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

namespace Solves

variable {O : Type*} {w : X → I → Bool} {W : Set (Finset X)} {good : Finset X → O → Prop}
  {t n k : ℕ}

/-- A common valid output needs no queries. -/
theorem constant (o : O) (h : ∀ A ∈ W, good A o) : Solves w W good t n :=
  ⟨.done o, by simp [QueryTree.depth], h⟩

/-- Keep a strategy while weakening its output guarantee. -/
theorem changeGoal {good' : Finset X → O → Prop} (plan : Solves w W good t n)
    (h : ∀ A ∈ W, ∀ o, good A o → good' A o) : Solves w W good' t n := by
  obtain ⟨T, fit, ok⟩ := plan
  exact ⟨T, fit, fun A ha => h A ha _ (ok A ha)⟩

/-- Query a fixed finite family, then use one continuation per class of
indistinguishable populations. A representative of a nonempty class suffices
to specify its continuation. Inconsistent transcripts stop immediately. -/
theorem round [Nonempty O] (Q : Finset (Finset I)) (legal : ∀ S ∈ Q, S.card ≤ t)
    (budget : Q.card + k ≤ n)
    (child : ∀ A ∈ W, Solves w {B | B ∈ W ∧ Agree w Q A B} good t k) :
    Solves w W good t n := by
  let compatible (r : Finset I → Set (I → Bool)) :=
    {B | B ∈ W ∧ ∀ S ∈ Q, reply w B S = r S}
  have plan (r) : Solves w (compatible r) good t k := by
    by_cases h : (compatible r).Nonempty
    · obtain ⟨A, ha, ans⟩ := h
      obtain ⟨T, fit, corr⟩ := child A ha
      refine ⟨T, fit, ?_⟩
      rintro B ⟨hb, eq⟩
      exact corr B ⟨hb, fun S hs => (ans S hs).trans (eq S hs).symm⟩
    · exact constant (Classical.arbitrary _) fun B hb => (h ⟨B, hb⟩).elim
  unfold Solves at plan
  choose next fit corr using plan
  let first := QueryTree.askAll Q.toList (fun _ => (∅ : Set (I → Bool)))
  refine ⟨first.bind next, ?_, ?_⟩
  · intro r
    have ok := fit (first.run r) r
    constructor
    · rw [QueryTree.depth_bind, show first.depth r = Q.card by simp [first]]
      exact (Nat.add_le_add_left ok.1 _).trans budget
    · intro S hs
      rw [QueryTree.queries_bind, show first.queries r = Q.toList by simp [first]] at hs
      exact (List.mem_append.mp hs).elim
        (fun h => legal S (Finset.mem_toList.mp h)) (ok.2 S)
  · intro A ha
    rw [QueryTree.run_bind]
    refine corr _ A ⟨ha, fun S hs => ?_⟩
    simp [first, QueryTree.run_askAll, hs]

end Solves

end WeakBatch

end RankingsWithoutFrequencies.Foundations.Choice
