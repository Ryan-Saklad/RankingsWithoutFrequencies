module

public import RankingsWithoutFrequencies.Foundations.Decision.Expectation
public import RankingsWithoutFrequencies.Foundations.Divergence.Hellinger
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Exact reports with one missing direction

A draw chooses a linear report of a fixed unknown probability vector.
The score and all reports are fixed before the draw. There is no sampling
variation within a report. Error is averaged over the draw, and the same
unknown probability vector is used in every summand.
-/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Decision RankingsWithoutFrequencies.Foundations.Probability
open RankingsWithoutFrequencies.Foundations.Divergence (affinity)
open Finset

namespace RankPanel

variable {X I Y : Type*} [Fintype X] [Fintype I]

/-- Balanced, pairwise orthogonal signs under a reference law. The
reference may be nonuniform and may have zero entries. -/
structure OrthogonalSigns (μ : X → ℝ) (v : I → X → ℝ) : Prop where
  law : IsProbVec μ
  sign : ∀ i x, v i x = 1 ∨ v i x = -1
  balanced : ∀ i, expectation μ (v i) = 0
  orthogonal : ∀ i j, i ≠ j → expectation μ (v i * v j) = 0

/-- The square-root contrast between the two sign classes. -/
def contrast (μ v p : X → ℝ) : ℝ :=
  2 * affinity μ p * (∑ x, v x * Real.sqrt (μ x * p x))

variable [AddCommGroup Y] [Module ℝ Y]

/-- On signed changes of total mass zero, the null space of the report
is exactly the line in direction μ times v. -/
def MissingLine (μ v : X → ℝ) (A : (X → ℝ) →ₗ[ℝ] Y) : Prop :=
  ∀ z, (∑ x, z x) = 0 → (A z = 0 ↔ ∃ t : ℝ, z = t • (μ * v))

/-- Squared error of an estimate using only the draw index and its report. -/
def error (π : I → ℝ) (A : I → (X → ℝ) →ₗ[ℝ] Y) (b : (X → ℝ) →ₗ[ℝ] ℝ)
    (Q : I → Y → ℝ) (p : X → ℝ) : ℝ :=
  expectation π fun i => (Q i (A i p) - b p)^2

/-- Attainable upper bounds using arbitrary functions of the report. -/
def levels (π : I → ℝ) (A : I → (X → ℝ) →ₗ[ℝ] Y) (b : (X → ℝ) →ₗ[ℝ] ℝ) : Set ℝ :=
  {r | ∃ Q : I → Y → ℝ, ∀ p, IsProbVec p → error π A b Q p ≤ r}

/-- Attainable upper bounds allowing an intercept and a linear functional
of each report, both chosen separately for each draw. -/
def affineLevels (π : I → ℝ) (A : I → (X → ℝ) →ₗ[ℝ] Y) (b : (X → ℝ) →ₗ[ℝ] ℝ) : Set ℝ :=
  {r | ∃ Q : I → Y →ᵃ[ℝ] ℝ, ∀ p, IsProbVec p → error π A b (fun i => Q i) p ≤ r}

end RankPanel

open RankPanel

variable {X I Y : Type*} [Fintype X] [Fintype I] [AddCommGroup Y] [Module ℝ Y]

/-- A single estimator of each missing sign mean works on the entire
simplex. Each error is bounded by its square-root contrast, and the
sum of squared contrasts is at most one at every law. -/
def GreedyRankPanelPrediction (μ : X → ℝ) (v : I → X → ℝ)
    (A : I → (X → ℝ) →ₗ[ℝ] Y) : Prop :=
  ∃ Q : I → Y → ℝ, ∀ p, IsProbVec p →
    (∀ i, |Q i (A i p) - expectation p (v i)| ≤ |contrast μ (v i) p|) ∧
    (∑ i, (contrast μ (v i) p)^2) ≤ 1

/-- Exact minimax levels on the probability simplex. The affine risk is
the sum of the weighted squared responses to the missing directions.
The unrestricted risk is their maximum. Both levels are attained. -/
def GreedyRankPanel [Nonempty I] (μ : X → ℝ) (v : I → X → ℝ) (π : I → ℝ)
    (A : I → (X → ℝ) →ₗ[ℝ] Y) (b : (X → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  IsLeast (affineLevels π A b) (∑ i, π i * (b (μ * v i))^2) ∧
  IsLeast (levels π A b) (univ.sup' univ_nonempty fun i => π i * (b (μ * v i))^2)

end RankingsWithoutFrequencies.Foundations.Choice

end
