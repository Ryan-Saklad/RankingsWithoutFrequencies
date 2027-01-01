module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyInterpolation
import Mathlib.Tactic

@[expose] public section

/-! # Separating extreme event fits by third moments -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

namespace FiniteEventIdentification

private theorem extend {F : Set (Ω → ℝ)} (p q w : Ω → ℝ)
    (agree : ∀ f ∈ F, expectation p (f*w) = expectation q (f*w))
    {f : Ω → ℝ} (hf : f ∈ Submodule.span ℝ F) :
    expectation p (f*w) = expectation q (f*w) := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact agree x hx
  | zero => simp [expectation]
  | add x y _ _ hx hy =>
      rw [add_mul]
      change expectation p (fun i => (x*w) i + (y*w) i) =
        expectation q (fun i => (x*w) i + (y*w) i)
      rw [expectation_add, expectation_add, hx, hy]
  | smul c x _ hx =>
      rw [smul_mul_assoc]
      change expectation p (fun i => c * (x*w) i) = expectation q (fun i => c * (x*w) i)
      rw [expectation_const_mul, expectation_const_mul, hx]

/-- Localized square moments of linear combinations of the reported indicators
are determined by intersections of two reports with the localization event. -/
theorem square {p q : Ω → ℝ} {E : Set (Set Ω)} {S : Set Ω}
    (agree : ∀ A ∈ E, ∀ B ∈ E, eventMass p (A ∩ B ∩ S) = eventMass q (A ∩ B ∩ S))
    {f : Ω → ℝ}
    (hf : f ∈ Submodule.span ℝ ((fun A : Set Ω => A.indicator (fun _ => (1 : ℝ))) '' E)) :
    (∑ i ∈ univ.filter (· ∈ S), p i * (f i)^2) =
      ∑ i ∈ univ.filter (· ∈ S), q i * (f i)^2 := by
  let I (A : Set Ω) := A.indicator fun _ => (1 : ℝ)
  have eq : expectation p (f*(f*I S)) = expectation q (f*(f*I S)) := by
    refine extend p q (f*I S) ?_ hf
    rintro _ ⟨A, hA, rfl⟩
    change expectation p (I A*(f*I S)) = expectation q (I A*(f*I S))
    rw [mul_left_comm (I A) f]
    refine extend p q (I A*I S) ?_ hf
    rintro _ ⟨B, hB, rfl⟩
    change expectation p (I B*(I A*I S)) = expectation q (I B*(I A*I S))
    have hI : I B*(I A*I S) = I (A ∩ B ∩ S) := by
      funext i
      by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [I, a, b, Set.indicator]
    rw [hI]
    exact (expectation_indicator p _).trans ((agree A hA B hB).trans
      (expectation_indicator q _).symm)
  have calc_sum (w : Ω → ℝ) : expectation w (f*(f*I S)) =
      ∑ i ∈ univ.filter (· ∈ S), w i * (f i)^2 := by
    rw [expectation, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases a : i ∈ S <;> simp [I, a, pow_two]
  rwa [calc_sum, calc_sum] at eq

end FiniteEventIdentification

/-- Interpolation on the extreme support isolates an atom. Its square has zero
mass under the competing law on every separating violation. -/
theorem finiteEventIdentification : FiniteEventIdentification Ω := by
  intro E D whole allD sep p q he hq agree
  have hp : IsProbVec p := he.1.1
  have bound (x : Ω) : p x ≤ q x := by
    rcases (hp.1 x).eq_or_lt with hx | hx
    · exact hx ▸ hq.1 x
    obtain ⟨f, hf, interp⟩ := FiniteEventIdentification.interpolate whole he
      (fun i => if i = x then 1 else 0)
    have fx : f x = 1 := by simpa using interp x hx
    have off (y : Ω) (ne : y ≠ x) : p y * (f y)^2 = 0 := by
      rcases (hp.1 y).eq_or_lt with hy | hy
      · rw [← hy, zero_mul]
      · simp [interp y hy, ne]
    have matchS (S) (hS : S ∈ D) := FiniteEventIdentification.square
      (fun A hA B hB => agree A hA B hB S hS) hf
    have vanish (y : Ω) (ne : y ≠ x) : q y * (f y)^2 = 0 := by
      obtain ⟨S, hS, miss, hit⟩ := sep x y ne.symm
      have empty : (∑ i ∈ univ.filter (· ∈ S), q i * (f i)^2) = 0 := by
        rw [← matchS S hS]
        exact sum_eq_zero fun i hi => off i (fun eq => miss (eq ▸ (mem_filter.mp hi).2))
      exact (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hq.1 i)
        (sq_nonneg (f i)))).mp empty y (mem_filter.mpr ⟨mem_univ _, hit⟩)
    have same : (∑ i, p i * (f i)^2) = ∑ i, q i * (f i)^2 := by simpa using matchS _ allD
    rw [Fintype.sum_eq_single x off, Fintype.sum_eq_single x vanish, fx, one_pow,
      mul_one, mul_one] at same
    exact same.le
  have nothing : (∑ i, (q i - p i)) = 0 := by rw [sum_sub_distrib, hq.2, hp.2, sub_self]
  exact funext fun i => (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (bound j))).mp nothing i (mem_univ i))).symm

end RankingsWithoutFrequencies.Foundations.Choice
