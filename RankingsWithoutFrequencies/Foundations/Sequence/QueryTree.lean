module

public import Mathlib.Tactic

@[expose] public section

/-!
# Adaptive query trees

A deterministic adaptive procedure that queries an oracle `Q → A` and finally
outputs a value in `O` is a well-founded tree: a leaf `done o`, or a node
`ask q next` that queries `q` and continues with `next a` on the answer `a`.
The choice of every query and the decision to stop may depend on all earlier
answers.

* `run oracle t` is the output, `queries oracle t` the queries actually asked
  (in order, repetitions included), `transcript oracle t` the query/answer pairs.
* `depth oracle t` is the number of queries on the realized path and
  `distinctQueries oracle t` the set of distinct queries asked.
* `run_congr`: two oracles agreeing on the queries actually asked give the same
  run. This is the basic fact behind every adaptive-query lower bound.

`Transcript Q A := List (Q × A)` is also the type of an interaction log
(actions with their responses).
-/

namespace RankingsWithoutFrequencies.Foundations.Sequence

universe u v w

/-- A chronological log of queries (or actions) with their answers. -/
abbrev Transcript (Q : Type u) (A : Type v) := List (Q × A)

/-- A deterministic adaptive query strategy with output in `O`. -/
inductive QueryTree (Q : Type u) (A : Type v) (O : Type w) : Type (max u v w) where
  | done (out : O)
  | ask (q : Q) (next : A → QueryTree Q A O)

namespace QueryTree

variable {Q : Type u} {A : Type v} {O : Type w} {P : Type*}

/-- The output of the strategy against an oracle. -/
def run (oracle : Q → A) : QueryTree Q A O → O
  | .done o => o
  | .ask q next => run oracle (next (oracle q))

/-- The queries actually asked, in order. -/
def queries (oracle : Q → A) : QueryTree Q A O → List Q
  | .done _ => []
  | .ask q next => q :: queries oracle (next (oracle q))

/-- The queries actually asked together with the answers received. -/
def transcript (oracle : Q → A) : QueryTree Q A O → Transcript Q A
  | .done _ => []
  | .ask q next => (q, oracle q) :: transcript oracle (next (oracle q))

/-- The number of queries on the realized path. -/
def depth (oracle : Q → A) (t : QueryTree Q A O) : ℕ := (queries oracle t).length

/-- The distinct queries asked on the realized path. -/
def distinctQueries [DecidableEq Q] (oracle : Q → A) (t : QueryTree Q A O) : Finset Q :=
  (queries oracle t).toFinset

/-- Sequential composition: run `t`, then the strategy chosen from its output. -/
def bind (t : QueryTree Q A O) (f : O → QueryTree Q A P) : QueryTree Q A P :=
  match t with
  | .done o => f o
  | .ask q next => .ask q fun a => (next a).bind f

/-- The longest path over all answers. -/
def maxDepth [Fintype A] : QueryTree Q A O → ℕ
  | .done _ => 0
  | .ask _ next => (Finset.univ.sup fun a => maxDepth (next a)) + 1

@[simp] theorem run_done (oracle : Q → A) (o : O) : run oracle (.done o : QueryTree Q A O) = o :=
  rfl

@[simp] theorem run_ask (oracle : Q → A) (q : Q) (next : A → QueryTree Q A O) :
    run oracle (.ask q next) = run oracle (next (oracle q)) := rfl

@[simp] theorem queries_done (oracle : Q → A) (o : O) :
    queries oracle (.done o : QueryTree Q A O) = [] := rfl

@[simp] theorem queries_ask (oracle : Q → A) (q : Q) (next : A → QueryTree Q A O) :
    queries oracle (.ask q next) = q :: queries oracle (next (oracle q)) := rfl

@[simp] theorem transcript_done (oracle : Q → A) (o : O) :
    transcript oracle (.done o : QueryTree Q A O) = [] := rfl

@[simp] theorem transcript_ask (oracle : Q → A) (q : Q) (next : A → QueryTree Q A O) :
    transcript oracle (.ask q next) = (q, oracle q) :: transcript oracle (next (oracle q)) := rfl

/-- The queries are the first components of the transcript. -/
theorem transcript_map_fst (oracle : Q → A) (t : QueryTree Q A O) :
    (transcript oracle t).map Prod.fst = queries oracle t := by
  induction t with
  | done => rfl
  | ask q next ih => simp [ih]

/-- Every answer in the transcript is the oracle's answer. -/
theorem transcript_eq_map (oracle : Q → A) (t : QueryTree Q A O) :
    transcript oracle t = (queries oracle t).map fun q => (q, oracle q) := by
  induction t with
  | done => rfl
  | ask q next ih => simp [ih]

/-- Oracles that agree on the queries actually asked give the same output. -/
theorem run_congr (t : QueryTree Q A O) (f g : Q → A)
    (agree : ∀ q ∈ queries f t, f q = g q) : run f t = run g t := by
  induction t with
  | done => rfl
  | ask q next ih =>
    have hq := agree q (by simp)
    simp only [run_ask, ← hq]
    exact ih _ fun r hr => agree r (by simp [hr])

/-- Oracles that agree on the queries actually asked ask the same queries. -/
theorem queries_congr (t : QueryTree Q A O) (f g : Q → A)
    (agree : ∀ q ∈ queries f t, f q = g q) : queries f t = queries g t := by
  induction t with
  | done => rfl
  | ask q next ih =>
    have hq := agree q (by simp)
    simp only [queries_ask, ← hq]
    exact congrArg _ (ih _ fun r hr => agree r (by simp [hr]))

theorem transcript_congr (t : QueryTree Q A O) (f g : Q → A)
    (agree : ∀ q ∈ queries f t, f q = g q) : transcript f t = transcript g t := by
  rw [transcript_eq_map, transcript_eq_map, ← queries_congr t f g agree]
  exact List.map_congr_left fun q hq => by rw [agree q hq]

@[simp] theorem run_bind (oracle : Q → A) (t : QueryTree Q A O) (f : O → QueryTree Q A P) :
    run oracle (t.bind f) = run oracle (f (run oracle t)) := by
  induction t with
  | done => rfl
  | ask q next ih => exact ih _

@[simp] theorem queries_bind (oracle : Q → A) (t : QueryTree Q A O) (f : O → QueryTree Q A P) :
    queries oracle (t.bind f) = queries oracle t ++ queries oracle (f (run oracle t)) := by
  induction t with
  | done => rfl
  | ask q next ih => exact congrArg (List.cons q) (ih _)

theorem depth_bind (oracle : Q → A) (t : QueryTree Q A O) (f : O → QueryTree Q A P) :
    depth oracle (t.bind f) = depth oracle t + depth oracle (f (run oracle t)) := by
  simp [depth]

theorem card_distinctQueries_le_depth [DecidableEq Q] (oracle : Q → A) (t : QueryTree Q A O) :
    (distinctQueries oracle t).card ≤ depth oracle t :=
  List.toFinset_card_le _

theorem depth_le_maxDepth [Fintype A] (oracle : Q → A) (t : QueryTree Q A O) :
    depth oracle t ≤ maxDepth t := by
  induction t with
  | done => simp [depth]
  | ask q next ih =>
    simp only [depth, queries_ask, List.length_cons, maxDepth] at ih ⊢
    exact Nat.succ_le_succ ((ih _).trans (Finset.le_sup (f := fun a => maxDepth (next a))
      (Finset.mem_univ _)))

end QueryTree

end RankingsWithoutFrequencies.Foundations.Sequence
