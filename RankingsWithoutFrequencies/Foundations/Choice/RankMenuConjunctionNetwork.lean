module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionMix
public import RankingsWithoutFrequencies.Foundations.Combinatorics.IntegralMaxFlow
import Mathlib.Tactic

@[expose] public section

/-! # Network for maximizing simultaneous winners and their complement

An edge (i,A) adds i to A.erase i. If the edge witnesses any specified
winner's failure, redirect its head to a new sink. For an upper bound give
such edges zero capacity and aim for the full set. For a lower bound keep
them and aim for the new sink. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPrefix

open Finset RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Combinatorics
open scoped Classical

universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable (ok : V → Finset V → Prop) (upper : Bool) (f : V → Finset V → ℕ)

private def src (e : V × Finset V) : Option (Finset V) := some (e.2.erase e.1)

private noncomputable def dst (e : V × Finset V) : Option (Finset V) :=
  if ok e.1 e.2 then some e.2 else none

private noncomputable def cap (e : V × Finset V) : ℕ :=
  if upper = true → ok e.1 e.2 then f e.1 e.2 else 0

private def sink (upper : Bool) : Option (Finset V) :=
  if upper then some univ else none

omit [Fintype V] [LinearOrder V] in
private theorem cap_le (e : V × Finset V) : cap ok upper f e ≤ f e.1 e.2 := by
  unfold cap
  split <;> simp

private theorem out_sum {R : Type*} [AddCommMonoid R] (w : V × Finset V → R)
    (hw : ∀ i A, i ∉ A → w (i, A) = 0) (A : Finset V) :
    (∑ e with src e = some A, w e) =
      ∑ i ∈ univ.filter (· ∉ A), w (i, insert i A) := by
  rw [sum_filter, Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [src, Option.some.injEq]
  by_cases hi : i ∈ A
  · have ne (B : Finset V) : B.erase i ≠ A := fun h => notMem_erase i B (h.symm ▸ hi)
    simp [ne, hi]
  rw [ite_eq_left hi, sum_eq_single (insert i A)]
  · simp [erase_insert hi]
  · intro B _ ne
    by_cases hin : i ∈ B
    · rw [ite_eq_right]
      intro eq
      exact ne ((insert_erase hin).symm.trans (congrArg (insert i) eq))
    simp [hw i B hin]
  · simp

private theorem in_sum {R : Type*} [AddCommMonoid R] (w : V × Finset V → R)
    (A : Finset V) :
    (∑ e with dst ok e = some A, w e) =
      ∑ i, if ok i A then w (i, A) else 0 := by
  rw [sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single A]
  · simp [dst]
  · intro B _ ne
    simp [dst, ne]
  · simp

omit [LinearOrder V] in
private theorem target_ne [Nonempty V] :
    some (∅ : Finset V) ≠ sink upper := by
  have nonempty : (univ : Finset V) ≠ ∅ := univ_nonempty.ne_empty
  cases upper <;> simp [sink, nonempty.symm]

omit [LinearOrder V] in
private theorem outside {A : Finset V} :
    some A ≠ sink upper ↔ (A = univ → upper = false) := by
  cases upper <;> simp [sink]

private theorem capacity_source {K : ℕ} (flow : IntegralRankFlow f K)
    (e : V × Finset V) (he : dst ok e = some ∅) : cap ok upper f e = 0 := by
  obtain ⟨i,A⟩ := e
  have eq : A = ∅ := by
    simp only [dst] at he
    split at he <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst A
  exact Nat.eq_zero_of_le_zero ((cap_le ok upper f (i, ∅)).trans_eq
    (flow.zero_of_notMem _ _ (notMem_empty _)))

private theorem natural_marks {K : ℕ} (flow : IntegralRankFlow f K)
    (m : V × Finset V → ℕ) (bound : ∀ e, m e ≤ cap ok upper f e)
    (balance : ∀ B, B ≠ some ∅ → B ≠ sink upper →
      (∑ e with src e = B, m e) = ∑ e with dst ok e = B, m e) :
    Feasible ok upper f (fun i A => m (i,A)) (∑ e with src e = some ∅, m e) := by
  have le (i : V) (A : Finset V) : m (i,A) ≤ f i A :=
    (bound (i,A)).trans (cap_le ok upper f _)
  have zero (i : V) (A : Finset V) (hi : i ∉ A) : m (i,A) = 0 :=
    Nat.eq_zero_of_le_zero ((le i A).trans_eq (flow.zero_of_notMem _ _ hi))
  refine ⟨le, ?_, ?_⟩
  · intro i A hu bad
    have b := bound (i,A)
    simpa [cap, hu, bad] using b
  intro A stop
  by_cases h : A = ∅
  · subst A
    rw [out_sum m zero]
    simp [rankFlowOutgoing, fun i => zero i ∅ (notMem_empty _)]
  have eq := balance (some A) (by simpa using h) ((outside upper).mpr stop)
  rw [out_sum m zero, in_sum ok m] at eq
  simpa only [ite_eq_right h, add_zero, rankFlowOutgoing] using eq.symm

/-- Scaled report loads bound the marks of every competing law. -/
private theorem marked_le {p : Equiv.Perm V → ℝ} (hp : IsProbVec p) {K : ℕ}
    (loads : ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A) (e : V × Finset V) :
    marks ok upper p K e.1 e.2 ≤ (cap ok upper f e : ℝ) := by
  by_cases pass : upper = true → ok e.1 e.2
  · rw [cap, ite_eq_left pass, ← loads]
    exact marks_bound ok upper p K hp _ _
  push Not at pass
  rw [pass.1, marks_valid ok p K e.1 e.2 pass.2]
  exact Nat.cast_nonneg _

private theorem marked_zero {p : Equiv.Perm V → ℝ} (hp : IsProbVec p) {K : ℕ}
    (loads : ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A)
    (flow : IntegralRankFlow f K) (i : V) (A : Finset V) (hi : i ∉ A) :
    marks ok upper p K i A = 0 := by
  have b := marks_bound ok upper p K hp i A
  rw [loads, flow.zero_of_notMem i A hi, Nat.cast_zero] at b
  exact le_antisymm b (marks_nonneg ok upper p K hp i A)

private theorem marked_balance {p : Equiv.Perm V → ℝ} (hp : IsProbVec p) {K : ℕ}
    (loads : ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A)
    (flow : IntegralRankFlow f K)
    (B : Option (Finset V)) (hs : B ≠ some ∅) (ht : B ≠ sink upper) :
    (∑ e with src e = B, marks ok upper p K e.1 e.2) =
      ∑ e with dst ok e = B, marks ok upper p K e.1 e.2 := by
  cases B with
  | some A =>
    rw [out_sum (fun e => marks ok upper p K e.1 e.2) (marked_zero ok upper f hp loads flow),
        in_sum ok (fun e => marks ok upper p K e.1 e.2)]
    exact marks_balance ok upper p K A (by simpa using hs) ((outside upper).mp ht)
  | none =>
    have up : upper = true := by cases upper <;> simp_all [sink]
    subst upper
    have no (e : V × Finset V) : src e ≠ none := by simp [src]
    rw [sum_eq_zero (fun e he => (no e (mem_filter.mp he).2).elim)]
    symm
    apply sum_eq_zero
    intro e he
    have bad : ¬ok e.1 e.2 := by simpa [dst] using (mem_filter.mp he).2
    exact marks_valid ok p K _ _ bad

/-- The two networks produce integral marks whose value dominates the scaled
target probability under every ranking law inducing the specified edge loads. -/
theorem maximum [Nonempty V] {K : ℕ} (flow : IntegralRankFlow f K) :
    ∃ (g : V → Finset V → ℕ) (J : ℕ), Feasible ok upper f g J ∧
      ∀ (p : Equiv.Perm V → ℝ), IsProbVec p →
        (∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A) →
        (K : ℝ) * eventMass p (target ok upper) ≤ J := by
  obtain ⟨m, bound, balance, best⟩ :=
    exists_integral_max_flow.{u,u} src (dst ok) (cap ok upper f) (some ∅) (sink upper)
      (target_ne upper) (capacity_source ok upper f flow)
  refine ⟨_, _, natural_marks ok upper f flow m bound balance, ?_⟩
  intro p hp loads
  have value := best (fun e => marks ok upper p K e.1 e.2)
    (fun e => marks_nonneg ok upper p K hp _ _)
    (marked_le ok upper f hp loads) (marked_balance ok upper f hp loads flow)
  rw [out_sum (fun e => marks ok upper p K e.1 e.2)
      (marked_zero ok upper f hp loads flow), marks_value] at value
  exact value

end RankingsWithoutFrequencies.Foundations.Choice.RankPrefix
