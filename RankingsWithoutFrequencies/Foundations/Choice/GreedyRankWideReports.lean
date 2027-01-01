module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSyntaxStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchWitness

@[expose] public section

/-! # Translating adaptive queries and bounding all branches -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakJoin
open scoped Classical

namespace WeakBatch

/-- Translate queries without increasing width, decode answers, and
stop before any illegal question. A class of runs satisfying the original
bounds is preserved exactly. All other oracles also respect the new
bounds, even when some of their answers are not realizable. -/
theorem translate_tree {I J A B X O : Type*} [Nonempty X]
    (old : X → Finset I → A) (new : X → Finset J → B)
    (convert : Finset I → Finset J)
    (len : ∀ S, (convert S).card ≤ S.card)
    (determines : ∀ S x y, new x (convert S) = new y (convert S) → old x S = old y S)
    (T : QueryTree (Finset I) A O) (t q : ℕ) :
    ∃ U : QueryTree (Finset J) B O,
      (∀ r, U.depth r ≤ q ∧ ∀ S ∈ U.queries r, S.card ≤ t) ∧
      ∀ x, T.depth (old x) ≤ q → (∀ S ∈ T.queries (old x), S.card ≤ t) →
        U.run (new x) = T.run (old x) := by
  induction q generalizing T with
  | zero =>
    cases T with
    | done o => exact ⟨.done o,by simp [QueryTree.depth],fun _ _ _ => rfl⟩
    | ask S next =>
      refine ⟨.done ((.ask S next : QueryTree (Finset I) A O).run (old (Classical.arbitrary X))),
        by simp [QueryTree.depth],?_⟩
      intro x depth
      simp [QueryTree.depth] at depth
  | succ q ih =>
    cases T with
    | done o => exact ⟨.done o,by simp [QueryTree.depth],fun _ _ _ => rfl⟩
    | ask S next =>
      by_cases fit : S.card ≤ t
      case neg =>
        refine ⟨.done ((.ask S next : QueryTree (Finset I) A O).run (old (Classical.arbitrary X))),
          by simp [QueryTree.depth],?_⟩
        exact fun _ _ legal => (fit (legal S (List.mem_cons_self ..))).elim
      let f := fun x => new x (convert S)
      let decode := fun b => old (Function.invFun f b) S
      have correct (x) : decode (new x (convert S)) = old x S :=
        determines _ _ _ (Function.invFun_eq (f := f) ⟨x,rfl⟩)
      choose U safe keep using fun a => ih (next a)
      refine ⟨.ask (convert S) (fun b => U (decode b)),?_,?_⟩
      · intro r
        have ok := safe (decode (r (convert S))) r
        refine ⟨Nat.succ_le_succ ok.1,?_⟩
        intro Y hy
        rcases List.mem_cons.mp hy with eq | mem
        · exact eq.symm ▸ (len S).trans fit
        · exact ok.2 Y mem
      · intro x depth legal
        rw [QueryTree.run_ask,correct,QueryTree.run_ask]
        exact keep _ x (Nat.le_of_succ_le_succ depth)
          (fun Y hy => legal Y (List.mem_cons_of_mem _ hy))

variable {X I J O : Type*} {w : X → I → Bool}
    {A B : Finset X} {W : Set (Finset X)} {good : Finset X → O → Prop} {t q : ℕ}

/-- Equal finite reports are exactly equal reply cylinders. No
extension of a word off the queried coordinates contains information. -/
theorem profileReport_eq_iff (S : Finset I) :
    profileReport w A S = profileReport w B S ↔ reply w A S = reply w B S := by
  have proj : profileReport w A S = profileReport w B S ↔
      profiles w S A = profiles w S B := by simp [profileReport]
  rw [proj]
  constructor
  · intro eq
    have sub (U V : Finset X) (same : profiles w S U = profiles w S V) :
        reply w U S ⊆ reply w V S := by
      rintro g ⟨x,hx,hg⟩
      have realized : code w S x ∈ profiles w S V := by
        rw [← same]
        exact mem_image_of_mem _ hx
      obtain ⟨z,hz,bits⟩ := mem_image.mp realized
      exact ⟨z,hz,fun i hi => (congrFun bits ⟨i,hi⟩).trans (hg i hi)⟩
    exact Set.Subset.antisymm (sub _ _ eq) (sub _ _ eq.symm)
  · intro eq
    have sub (U V : Finset X) (same : reply w U S = reply w V S) :
        profiles w S U ⊆ profiles w S V := by
      intro g mem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      obtain ⟨z,hz,words⟩ := match_word same hx
      exact mem_image.mpr ⟨z,hz,funext fun i => words i.1 i.2⟩
    exact Subset.antisymm (sub _ _ eq) (sub _ _ eq.symm)

end WeakBatch

open WeakBatch

/-- The two answer formats and the two conventions for enforcing
cost have the same attainable budgets. -/
theorem weakBatchProfileEquivalence {X I O : Type*} : WeakBatchProfileEquivalence X I O := by
  intro w W good t q
  constructor
  · rintro ⟨T,cost,ok⟩
    obtain ⟨U,safe,keep⟩ := translate_tree (reply w) (profileReport w) id (fun _ => le_rfl)
      (fun S _ _ => (profileReport_eq_iff S).mp) T t q
    refine ⟨U,?_⟩
    intro A ha
    exact ⟨(safe _).1,(safe _).2,
      (keep A (cost _).1 (cost _).2).symm ▸ ok A ha⟩
  · rintro ⟨T,ok⟩
    obtain ⟨U,safe,keep⟩ := translate_tree (profileReport w) (reply w) id (fun _ => le_rfl)
      (fun S _ _ => (profileReport_eq_iff S).mpr) T t q
    exact ⟨U,safe,fun A ha =>
      (keep A (ok A ha).1 (ok A ha).2.1).symm ▸ (ok A ha).2.2⟩

end RankingsWithoutFrequencies.Foundations.Choice
