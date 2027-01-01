module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefixStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchQuery

@[expose] public section

/-! # Spending the budget left by an adaptive weak-query tree -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch.SolvesWithReserve

variable {X I O R : Type*} {w : X → I → Bool} {W : Set (Finset X)}
  {G : Finset X → O → Prop} {J : Finset X → R → Prop}
  {t n : ℕ} {c : O → ℕ} {d : R → ℕ}

/-- Forget the reserve and keep the depth and width bounds. -/
theorem solves (plan : SolvesWithReserve w W G t n c) : Solves w W G t n := by
  obtain ⟨T,cost,ok⟩ := plan
  exact ⟨T,fun r => ⟨le_trans (Nat.le_add_right _ _) (cost r).1,(cost r).2⟩,ok⟩

/-- Zero reserve recovers ordinary feasibility at the same query count. -/
theorem zero_iff : SolvesWithReserve w W G t n (fun _ => 0) ↔ Solves w W G t n := by
  simp only [SolvesWithReserve,Solves,Nat.add_zero]

theorem constant (o : O) (cost : c o ≤ n) (ok : ∀ A ∈ W, G A o) :
    SolvesWithReserve w W G t n c :=
  ⟨.done o,by simp [QueryTree.depth,cost],ok⟩

/-- One more query, with the remaining budget and output charge on
every branch. No assumption about the consistency of the answer is needed. -/
theorem ask (S : Finset I) (width : S.card ≤ t)
    (child : ∀ r, SolvesWithReserve w {A | A ∈ W ∧ reply w A S = r} G t n c) :
    SolvesWithReserve w W G t (n+1) c := by
  unfold SolvesWithReserve at child
  choose T fit ok using child
  refine ⟨.ask S T, ?_,fun A ha => ok _ A ⟨ha,rfl⟩⟩
  intro r
  have size := (fit (r S) r).1
  constructor
  · simp only [QueryTree.depth,QueryTree.queries_ask,List.length_cons,QueryTree.run_ask]
    unfold QueryTree.depth at size
    omega
  · intro U hu
    exact (List.mem_cons.mp hu).elim (fun eq => eq.symm ▸ width) ((fit (r S) r).2 U)

/-- Discard optional outputs without increasing the reserve. -/
theorem postprocess (first : SolvesWithReserve w W G t n c)
    (f : O → R) (cost : ∀ o, d (f o) ≤ c o)
    (ok : ∀ A ∈ W, ∀ o, G A o → J A (f o)) :
    SolvesWithReserve w W J t n d := by
  obtain ⟨T,fit,good⟩ := first
  refine ⟨T.map f, ?_,?_⟩
  · intro r
    simp only [QueryTree.depth_map,QueryTree.run_map,QueryTree.queries_map]
    exact ⟨(Nat.add_le_add_left (cost _) _).trans (fit r).1,(fit r).2⟩
  · intro A ha
    rw [QueryTree.run_map]
    exact ok A ha _ (good A ha)

/-- Run a continuation whose worst-case cost is covered by the first
tree's actual output charge. -/
theorem follow (first : SolvesWithReserve w W G t n c)
    (next : ∀ o, Solves w {A | A ∈ W ∧ G A o} J t (c o)) :
    Solves w W J t n := by
  obtain ⟨T,fit,good⟩ := first
  unfold Solves at next
  choose F size ok using next
  refine ⟨T.bind F,?_,?_⟩
  · intro r
    have here := size (T.run r) r
    constructor
    · rw [QueryTree.depth_bind]
      exact (Nat.add_le_add_left here.1 _).trans (fit r).1
    · intro S hs
      rw [QueryTree.queries_bind] at hs
      exact (List.mem_append.mp hs).elim ((fit r).2 S) (here.2 S)
  · intro A ha
    rw [QueryTree.run_bind]
    exact ok _ A ⟨ha,good A ha⟩

end WeakBatch.SolvesWithReserve

end RankingsWithoutFrequencies.Foundations.Choice
