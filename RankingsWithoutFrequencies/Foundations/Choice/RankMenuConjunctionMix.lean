module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionPath
import Mathlib.Tactic

@[expose] public section

/-! # A ranking law supplies a fractional prefix flow -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPrefix

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (ok : V → Finset V → Prop) (upper : Bool)
variable (p : Equiv.Perm V → ℝ) (K : ℕ)

/-- Scaled weight of a selected path, with the other paths omitted. -/
noncomputable def weight (r : Equiv.Perm V) : ℝ :=
  if r ∈ target ok upper then (K : ℝ) * p r else 0

/-- Total selected weight on each marked prefix edge. -/
noncomputable def marks (i : V) (A : Finset V) : ℝ :=
  ∑ r, weight ok upper p K r * mark ok r i A

theorem marks_nonneg (hp : IsProbVec p) (i : V) (A : Finset V) :
    0 ≤ marks ok upper p K i A := by
  apply sum_nonneg
  intro r _
  have hn := hp.nonneg r
  unfold weight
  split <;> positivity

theorem marks_bound (hp : IsProbVec p) (i : V) (A : Finset V) :
    marks ok upper p K i A ≤ (K : ℝ) * rankEdgeMass p i A := by
  rw [rankEdgeMass, eventMass_def, mul_sum]
  apply sum_le_sum
  intro r _
  have hn := hp.nonneg r
  simp only [weight, mark, rankPathEdge, Set.mem_ofPred_eq]
  split_ifs <;> simp <;> positivity

theorem marks_valid (i : V) (A : Finset V) (bad : ¬ok i A) :
    marks ok true p K i A = 0 := by
  apply sum_eq_zero
  intro r _
  by_cases hit : r ∈ target ok true
  · simp [mark_valid ok r hit i A bad]
  simp [weight, hit]

private theorem outgoing (A : Finset V) :
    (∑ i ∈ univ.filter (· ∉ A), marks ok upper p K i (insert i A)) =
      ∑ r, weight ok upper p K r * (rankFlowOutgoing (mark ok r) A : ℝ) := by
  unfold marks
  rw [sum_comm]
  simp only [rankFlowOutgoing, Nat.cast_sum, mul_sum]

private theorem incoming (A : Finset V) :
    (∑ i, if ok i A then marks ok upper p K i A else 0) =
      ∑ r, weight ok upper p K r * ((∑ i, if ok i A then mark ok r i A else 0 : ℕ) : ℝ) := by
  simp only [Nat.cast_sum, mul_sum]
  rw [sum_comm (s := (univ : Finset (Equiv.Perm V)))]
  apply sum_congr rfl
  intro i _
  by_cases h : ok i A <;> simp [h, marks]

theorem marks_balance (A : Finset V) (hne : A ≠ ∅) (stop : A = univ → upper = false) :
    (∑ i ∈ univ.filter (· ∉ A), marks ok upper p K i (insert i A)) =
      ∑ i, if ok i A then marks ok upper p K i A else 0 := by
  rw [outgoing, incoming]
  apply sum_congr rfl
  intro r _
  by_cases h : r ∈ target ok upper
  · have flow := mark_balance ok r upper h A stop
    rw [ite_eq_right hne, add_zero] at flow
    rw [flow]
  simp [weight, h]

theorem marks_value [Nonempty V] :
    (∑ i ∈ univ.filter (· ∉ (∅ : Finset V)), marks ok upper p K i (insert i ∅)) =
      (K : ℝ) * eventMass p (target ok upper) := by
  rw [outgoing, eventMass_def, mul_sum]
  apply sum_congr rfl
  intro r _
  have zero : (∑ i, rankPathEdge r i ∅) = 0 := by
    exact sum_eq_zero fun i _ => (rankPathEdge_integralFlow r).zero_of_notMem _ _ (notMem_empty _)
  have h := (rankPathEdge_integralFlow r).balance ∅
  rw [zero, ite_eq_left rfl, ite_eq_right ((univ_nonempty (α := V)).ne_empty.symm), zero_add, add_zero] at h
  rw [mark_out, ite_eq_left (clean_empty ok r), ← h]
  by_cases hit : r ∈ target ok upper <;> simp [weight, hit]

end RankingsWithoutFrequencies.Foundations.Choice.RankPrefix
