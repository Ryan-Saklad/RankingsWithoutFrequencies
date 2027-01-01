module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideParallelStatement

@[expose] public section

/-! # Advancing all parallel tasks from their current joint answers -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

namespace WeakJoin

variable {I J X : Type*} {w : X → I → Bool} {L : Finset I} {m d : ℕ}
  {D : Set X}

/-- Agreement on an enlarged word restricts to any sublist. -/
theorem code_restrict {U : Finset I} {x y : X} (sub : L ⊆ U)
    (h : code w U x = code w U y) : code w L x = code w L y :=
  funext fun i => congrFun h ⟨i.1,sub i.2⟩

/-- A completed individual tree contributes no tests to the joint round. -/
def firstBatch : QueryTree (Finset I) (I → Bool) (I → Bool) → Finset I
  | .done _ => ∅
  | .ask S _ => S

/-- Resume after one individual answer. The continuation observes only
bits of the current batch. -/
noncomputable def continueBatch (f : I → Bool) :
    QueryTree (Finset I) (I → Bool) (I → Bool) →
      QueryTree (Finset I) (I → Bool) (I → Bool)
  | .done u => .done u
  | .ask S next => next (parallelBits f S)

theorem firstBatch_card {T : QueryTree (Finset I) (I → Bool) (I → Bool)}
    {o : Finset I → I → Bool} (bound : ∀ S ∈ T.queries o, S.card ≤ m) :
    (firstBatch T).card ≤ m := by
  cases T with
  | done _ => exact Nat.zero_le _
  | ask S next => exact bound S (List.mem_cons_self ..)

theorem continueBatch_ok (T : QueryTree (Finset I) (I → Bool) (I → Bool))
    {u v : I → Bool} (agree : ∀ i ∈ firstBatch T, v i = u i)
    (depth : T.depth (parallelBits u) ≤ d+1)
    (bound : ∀ S ∈ T.queries (parallelBits u), S.card ≤ m) :
    let R := continueBatch v T
    (R.depth (parallelBits u) ≤ d ∧ ∀ S ∈ R.queries (parallelBits u), S.card ≤ m) ∧
      R.run (parallelBits u) = T.run (parallelBits u) := by
  cases T with
  | done f => exact ⟨⟨Nat.zero_le _,bound⟩,rfl⟩
  | ask S next =>
    have ans : parallelBits v S = parallelBits u S := by
      funext i
      unfold parallelBits
      split
      · exact agree i (by assumption)
      · rfl
    simp only [continueBatch,ans]
    exact ⟨⟨Nat.le_of_succ_le_succ depth,fun Q hq => bound Q (List.mem_cons_of_mem _ hq)⟩,rfl⟩

/-- Each possible old word has a representative in A. An extension
requests all first batches belonging to those representatives. If two
objects still agree, they resume the same tasks on the same branch. -/
theorem ParallelIdentification.advance {A : Finset X}
    (jobs : ParallelIdentification J w D L m (d+1)) (inside : (A : Set X) ⊆ D)
    (cover : ∀ x ∈ D, code w L x ∈ profiles w L A) :
    ∃ Y : Finset I, Y.card ≤ A.card * m ∧ ParallelIdentification J w D (L ∪ Y) m d := by
  choose F c T total fit identify using fun a : ↥A => jobs a.1 (inside a.2)
  let B (a : ↥A) := (F a).biUnion fun j => firstBatch (T a j)
  let Y := A.attach.biUnion B
  have per (a : ↥A) : (B a).card ≤ m := by
    refine card_biUnion_le.trans ((sum_le_sum ?_).trans (total a))
    intro j hj
    exact firstBatch_card (fit a a.1 (inside a.2) rfl j hj).2
  refine ⟨Y,card_biUnion_le.trans ((sum_le_sum fun a _ => per a).trans_eq (by simp)), ?_⟩
  intro x hx
  obtain ⟨a,ha,hax⟩ := mem_image.mp (cover x hx)
  let v : ↥A := ⟨a,ha⟩
  let R (j) := continueBatch (w x) (T v j)
  have agree (y) (hy : code w (L ∪ Y) y = code w (L ∪ Y) x) :
      code w L y = code w L v.1 :=
    (code_restrict subset_union_left hy).trans hax.symm
  have here (y) (hy : y ∈ D) (eq : code w (L ∪ Y) y = code w (L ∪ Y) x)
      (j) (hj : j ∈ F v) :
      ((R j).depth (parallelBits (w y)) ≤ d ∧
        ∀ S ∈ (R j).queries (parallelBits (w y)), S.card ≤ c v j) ∧
        (R j).run (parallelBits (w y)) = (T v j).run (parallelBits (w y)) := by
    have h := fit v y hy (agree y eq) j hj
    refine continueBatch_ok _ ?_ h.1 h.2
    intro i hi
    have tested : i ∈ Y := mem_biUnion.mpr ⟨v,mem_attach _ _,
      mem_biUnion.mpr ⟨j,hj,hi⟩⟩
    exact (congrFun eq ⟨i,mem_union_right _ tested⟩).symm
  refine ⟨F v,c v,R,total v,fun y hy h j hj => (here y hy h j hj).1,?_⟩
  intro y hy ey z hz ez same
  exact identify v y hy (agree y ey) z hz (agree z ez) fun j hj =>
    (here y hy ey j hj).2.symm.trans ((same j hj).trans (here z hz ez j hj).2)

/-- With no remaining steps, the present word identifies the object. -/
theorem ParallelIdentification.separates (jobs : ParallelIdentification J w D L m 0) :
    Set.InjOn (code w L) D := by
  intro y hy z hz eq
  obtain ⟨F,c,T,_,fit,idn⟩ := jobs y hy
  refine idn y hy rfl z hz eq.symm fun j hj => ?_
  have h := (fit y hy rfl j hj).1
  cases ht : T j with
  | done u => rfl
  | ask S next => simp [ht,QueryTree.depth] at h

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
