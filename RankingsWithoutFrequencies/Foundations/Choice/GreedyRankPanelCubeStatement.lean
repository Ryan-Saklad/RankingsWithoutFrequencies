module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelStatement
public import RankingsWithoutFrequencies.Foundations.Probability.BalancedFlip
public import RankingsWithoutFrequencies.Foundations.Probability.Uniform

@[expose] public section

/-! # One missing histogram of binary comparisons

For each j there is a histogram of the joint answers on every coordinate
except j. Draw i hides histogram i. A cell of histogram j is indexed by
a full word, so each cell is listed twice with identical values.
-/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Decision RankingsWithoutFrequencies.Foundations.Probability
open Finset

namespace RankPanel.Cube

variable {I : Type*}

/-- Reverse all binary comparisons. -/
def opposite : (I → Bool) → I → Bool := flipAt Bool.not (fun _ => false)

variable [DecidableEq I]

/-- The second word in the histogram cell obtained by forgetting j. -/
def toggle (j : I) : (I → Bool) → I → Bool :=
  flipAt Bool.not (fun k => decide (k ≠ j))

/-- The observed histograms indexed by deleted coordinate and word.
The missing histogram has a fixed all-zero placeholder. -/
def report (i : I) : ((I → Bool) → ℝ) →ₗ[ℝ] (I → (I → Bool) → ℝ) where
  toFun p j x := if j = i then 0 else p x + p (toggle j x)
  map_add' p r := by
    ext j x
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' t p := by
    ext j x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

/-- For a nonempty set of comparisons the event of unanimous answers
consists of precisely the two constant words. -/
def agree (I : Type*) : ((I → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun p := p (fun _ => true) + p (fun _ => false)
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

variable [Fintype I]

/-- All laws invariant under reversing the answers together. -/
def Symmetric (p : (I → Bool) → ℝ) : Prop :=
  IsProbVec p ∧ ∀ x, p (opposite x) = p x

/-- All laws with fair individual comparisons. -/
def Fair (p : (I → Bool) → ℝ) : Prop :=
  IsProbVec p ∧ ∀ i, expectation p (fun x => boolSign (x i)) = 0

/-- The missing even product of signs for draw i, when the number of
coordinates is odd. -/
def character (i : I) (x : I → Bool) : ℝ :=
  ∏ j ∈ univ.erase i, boolSign (x j)

end RankPanel.Cube

open RankPanel RankPanel.Cube

/-- For the unanimity target, on an odd number of at least three
comparisons, the best affine and unrestricted guarantees differ by
the reciprocal of the largest probability of a missed histogram. -/
def GreedyRankPanelCube {I : Type*} [DecidableEq I] [Fintype I] [Nonempty I]
    (π : I → ℝ) (K : ((I → Bool) → ℝ) → Prop) : Prop :=
  IsLeast {r | ∃ Q : I → (I → (I → Bool) → ℝ) →ᵃ[ℝ] ℝ, ∀ p, K p →
    error π report (agree I) (fun i => Q i) p ≤ r} ((2 / (2:ℝ)^Fintype.card I)^2) ∧
  IsLeast {r | ∃ Q : I → (I → (I → Bool) → ℝ) → ℝ, ∀ p, K p →
    error π report (agree I) Q p ≤ r}
    ((univ.sup' univ_nonempty π) * (2 / (2:ℝ)^Fintype.card I)^2)

end RankingsWithoutFrequencies.Foundations.Choice

end
