module

public import RankingsWithoutFrequencies.Foundations.Decision.Expectation

@[expose] public section

/-! # Bilinearity of the finite covariance

`covariance w f g` is bilinear in `f` and `g` for any weights `w`, normalized or not, because
centering `f ↦ f - expectation w f` is linear:

* `centered_finset_sum`, `centered_const_mul`: centering commutes with finite sums and scaling;
* `covariance_sum_left`, `covariance_sum_right`: finite sums pass through either argument;
* `covariance_const_mul_left`, `covariance_const_mul_right`, `covariance_const_mul_both`:
  scalars factor out.

The product-moment form `E[fg] - E f E g` agrees with `covariance` for normalized weights
(`covariance_eq_sub`). -/

namespace RankingsWithoutFrequencies.Foundations.Decision

open Finset

variable {α ι : Type*} [Fintype α]

theorem centered_finset_sum (w : α → ℝ) (S : Finset ι) (f : ι → α → ℝ) (a : α) :
    centered w (fun b => ∑ j ∈ S, f j b) a = ∑ j ∈ S, centered w (f j) a := by
  simp only [centered, expectation_sum, sum_sub_distrib]

theorem centered_const_mul (w f : α → ℝ) (r : ℝ) (a : α) :
    centered w (fun b => r * f b) a = r * centered w f a := by
  simp only [centered, expectation_const_mul]
  ring

theorem covariance_sum_left (w : α → ℝ) (S : Finset ι) (f : ι → α → ℝ) (g : α → ℝ) :
    covariance w (fun a => ∑ j ∈ S, f j a) g = ∑ j ∈ S, covariance w (f j) g := by
  simp only [covariance, centered_finset_sum, sum_mul]
  exact expectation_sum S w _

theorem covariance_sum_right (w : α → ℝ) (S : Finset ι) (f : α → ℝ) (g : ι → α → ℝ) :
    covariance w f (fun a => ∑ j ∈ S, g j a) = ∑ j ∈ S, covariance w f (g j) := by
  rw [covariance_comm, covariance_sum_left]
  exact sum_congr rfl fun j _ => covariance_comm w _ _

theorem covariance_const_mul_left (w f g : α → ℝ) (r : ℝ) :
    covariance w (fun a => r * f a) g = r * covariance w f g := by
  simp only [covariance, centered_const_mul, mul_assoc]
  exact expectation_const_mul w _ r

theorem covariance_const_mul_right (w f g : α → ℝ) (r : ℝ) :
    covariance w f (fun a => r * g a) = r * covariance w f g := by
  rw [covariance_comm, covariance_const_mul_left, covariance_comm]

theorem covariance_const_mul_both (w f g : α → ℝ) (r s : ℝ) :
    covariance w (fun a => r * f a) (fun a => s * g a) = (r * s) * covariance w f g := by
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

end RankingsWithoutFrequencies.Foundations.Decision
