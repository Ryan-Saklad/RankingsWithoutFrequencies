module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelCubeSigns
import Mathlib.Tactic

@[expose] public section

/-! # Reversal averaging on complete and incomplete comparison tables -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPanel.Cube

open RankingsWithoutFrequencies.Foundations.Decision RankingsWithoutFrequencies.Foundations.Probability
open Finset

variable {I : Type*}

/-- Average each word's mass with that of its opposite. -/
def symmLaw (I : Type*) : ((I → Bool) → ℝ) →ₗ[ℝ] ((I → Bool) → ℝ) where
  toFun p x := (p x + p (opposite x)) / 2
  map_add' _ _ := by ext; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem symmLaw_apply (p : (I → Bool) → ℝ) (x : I → Bool) :
    symmLaw I p x = (p x + p (opposite x)) / 2 := rfl

theorem symmLaw_opposite (p : (I → Bool) → ℝ) (x : I → Bool) :
    symmLaw I p (opposite x) = symmLaw I p x := by
  simp only [symmLaw_apply,opposite_opposite,add_comm]

@[simp] theorem symmLaw_twice (p : (I → Bool) → ℝ) :
    symmLaw I (symmLaw I p) = symmLaw I p := by
  ext x
  rw [symmLaw_apply,symmLaw_opposite]
  ring

@[simp] theorem symmLaw_agree (p : (I → Bool) → ℝ) :
    agree I (symmLaw I p) = agree I p := by
  have pos : opposite (fun _ : I => true) = (fun _ => false) := by ext; simp
  have neg : opposite (fun _ : I => false) = (fun _ => true) := by ext; simp
  change symmLaw I p (fun _ => true) + symmLaw I p (fun _ => false) =
    p (fun _ => true) + p (fun _ => false)
  rw [symmLaw_apply,symmLaw_apply,pos,neg]
  ring

theorem symmLaw_prob [DecidableEq I] [Fintype I] {p : (I → Bool) → ℝ} (hp : IsProbVec p) :
    Symmetric (symmLaw I p) := by
  refine ⟨⟨fun x => div_nonneg (add_nonneg (hp.nonneg x) (hp.nonneg _)) (by norm_num),?_⟩,
    symmLaw_opposite p⟩
  have sum : (∑ x, p (opposite x)) = ∑ x, p x :=
    Fintype.sum_equiv (⟨opposite,opposite,opposite_opposite,opposite_opposite⟩ :
      Equiv.Perm (I → Bool)) _ _ fun _ => rfl
  simp only [symmLaw_apply,← sum_div,sum_add_distrib,sum,hp.sum_eq_one]
  norm_num

/-- Average opposite rows separately in each observed histogram. -/
def symmRows (I : Type*) : (I → (I → Bool) → ℝ) →ₗ[ℝ] (I → (I → Bool) → ℝ) where
  toFun y j := symmLaw I (y j)
  map_add' _ _ := by ext j x; simp
  map_smul' _ _ := by ext j x; simp

variable [DecidableEq I]

/-- Reversal averaging commutes with all observed deletions, so it can
be performed without the missing histogram. -/
theorem symmRows_report (i : I) (p : (I → Bool) → ℝ) :
    symmRows I (report i p) = report i (symmLaw I p) := by
  ext j x
  change (report i p j x + report i p j (opposite x)) / 2 = _
  simp only [report,LinearMap.coe_mk,AddHom.coe_mk,symmLaw_apply,toggle_opposite]
  split <;> ring

/-- Auxiliary experiment on the full simplex. It adds the antisymmetric
part of the law. This part vanishes on every reversal-invariant law. -/
def augmented (i : I) := (report i).prod (LinearMap.id - symmLaw I)

/-- From the raw histograms produce the augmented report for the
symmetrized law. -/
def toAugmented (I : Type*) : (I → (I → Bool) → ℝ) →ₗ[ℝ]
    (I → (I → Bool) → ℝ) × ((I → Bool) → ℝ) :=
  (symmRows I).prod 0

/-- From the augmented histograms produce the raw report for the
symmetrized law. -/
def fromAugmented (I : Type*) : (I → (I → Bool) → ℝ) × ((I → Bool) → ℝ) →ₗ[ℝ]
    (I → (I → Bool) → ℝ) :=
  (symmRows I).comp (LinearMap.fst _ _ _)

theorem toAugmented_report (i : I) (p : (I → Bool) → ℝ) :
    toAugmented I (report i p) = augmented i (symmLaw I p) := by
  simp [toAugmented,augmented,symmRows_report]

theorem fromAugmented_report (i : I) (p : (I → Bool) → ℝ) :
    fromAugmented I (augmented i p) = report i (symmLaw I p) :=
  symmRows_report _ _

end RankingsWithoutFrequencies.Foundations.Choice.RankPanel.Cube

end
