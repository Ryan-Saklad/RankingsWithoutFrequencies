module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyStatement
public import RankingsWithoutFrequencies.Foundations.Probability.TotalVariationTests
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

@[expose] public section

/-! # Interpolation on the support of an extreme fit

For a finite space this is the independence criterion for extreme moment laws
(see I. Pinelis, *On the extreme points of moments sets*, Theorems 1 and 7).
A signed perturbation annihilating all reports must vanish. Separating a function
from the span of the reports on the support would give just such a perturbation.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {E : Set (Set Ω)} {p : Ω → ℝ}

namespace FiniteEventIdentification

/-- A signed perturbation preserving the reports and supported where the extreme fit
is positive must be zero. -/
theorem no_perturbation (whole : Set.univ ∈ E)
    (he : p ∈ {w | IsProbVec w ∧ ∀ A ∈ E, eventMass p A = eventMass w A}.extremePoints ℝ)
    (d : Ω → ℝ) (hzero : ∀ i, p i = 0 → d i = 0)
    (hd : ∀ A ∈ E, eventMass d A = 0) : d = 0 := by
  have hp : IsProbVec p := he.1.1
  let B := (∑ i, |d i| / p i) + 1
  have pos : 0 < B := add_pos_of_nonneg_of_pos
    (sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hp.1 i)) zero_lt_one
  have small (i) : |B⁻¹ * d i| ≤ p i := by
    rcases (hp.1 i).eq_or_lt with hi | hi
    · rw [hzero i hi.symm, mul_zero, abs_zero, hi]
    have bound : |d i| / p i ≤ B := by
      apply le_trans (b := ∑ j, |d j| / p j)
      · exact single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hp.1 j)) (mem_univ i)
      · exact le_add_of_nonneg_right zero_le_one
    rw [abs_mul, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos]
    exact (div_le_iff₀ hi).mp bound
  let w (c : ℝ) (i : Ω) := p i + c * d i
  have fit (c : ℝ) (nn : ∀ i, 0 ≤ w c i) :
      IsProbVec (w c) ∧ ∀ A ∈ E, eventMass p A = eventMass (w c) A := by
    have eq (A) (hA : A ∈ E) : eventMass p A = eventMass (w c) A := by
      have hz := hd A hA
      rw [eventMass_eq_sum_filter] at hz
      rw [eventMass_eq_sum_filter, eventMass_eq_sum_filter]
      simp only [w, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
    exact ⟨⟨nn, by simpa [hp.2] using (eq _ whole).symm⟩, eq⟩
  have left := fit B⁻¹ (fun i => by
    change 0 ≤ p i + B⁻¹ * d i
    linarith [(abs_le.mp (small i)).1])
  have right := fit (-B⁻¹) (fun i => by
    change 0 ≤ p i + -B⁻¹ * d i
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (abs_le.mp (small i)).2)
  have eq : w B⁻¹ = p := he.2 left right (by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
    ring)
  funext i
  have vanish : B⁻¹ * d i = 0 := add_eq_left.mp (congrFun eq i)
  exact (mul_eq_zero.mp vanish).resolve_left (inv_ne_zero pos.ne')

/-- Every real function on the support of an extreme event fit is interpolated there
by a linear combination of the reported event indicators. -/
theorem interpolate (whole : Set.univ ∈ E)
    (he : p ∈ {w | IsProbVec w ∧ ∀ A ∈ E, eventMass p A = eventMass w A}.extremePoints ℝ)
    (f : Ω → ℝ) :
    ∃ g ∈ Submodule.span ℝ ((fun A : Set Ω => A.indicator (fun _ => (1 : ℝ))) '' E),
      ∀ i, 0 < p i → g i = f i := by
  let U := Submodule.span ℝ ((fun A : Set Ω => A.indicator (fun _ => (1 : ℝ))) '' E)
  let Z : Submodule ℝ (Ω → ℝ) := {
    carrier := {g | ∀ i, 0 < p i → g i = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := by
      intro a b ha hb i hi
      simp only [Pi.add_apply, ha i hi, hb i hi, add_zero]
    smul_mem' := by
      intro c a ha i hi
      simp only [Pi.smul_apply, ha i hi, smul_zero] }
  have incl : f ∈ U ⊔ Z := by
    by_contra h
    obtain ⟨φ, hf, kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have zero (g : Ω → ℝ) (hg : g ∈ U ⊔ Z) : φ g = 0 := by
      have hm : φ g ∈ (U ⊔ Z).map φ := Submodule.mem_map_of_mem hg
      rwa [kill, Submodule.mem_bot] at hm
    let d (i : Ω) := φ (Pi.single i 1)
    have rep (g : Ω → ℝ) : φ g = expectation d g := by
      calc
        φ g = φ (∑ i, g i • Pi.single i 1) := congrArg φ (pi_eq_sum_univ' g)
        _ = expectation d g := by
          rw [map_sum, expectation]
          exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have support (i) (hi : p i = 0) : d i = 0 := by
      apply zero _ (Submodule.mem_sup_right ?_)
      intro j hj
      have ne : j ≠ i := fun hji => by subst j; exact hj.ne' hi
      simp [ne]
    have reports (A) (hA : A ∈ E) : eventMass d A = 0 := by
      rw [← expectation_indicator, ← rep]
      exact zero _ (Submodule.mem_sup_left (Submodule.subset_span ⟨A, hA, rfl⟩))
    have empty := no_perturbation whole he d support reports
    exact hf (by rw [rep, empty]; simp [expectation])
  obtain ⟨g, hg, z, hz, rfl⟩ := Submodule.mem_sup.mp incl
  exact ⟨g, hg, fun i hi => by rw [Pi.add_apply, hz i hi, add_zero]⟩

end FiniteEventIdentification
end RankingsWithoutFrequencies.Foundations.Choice
