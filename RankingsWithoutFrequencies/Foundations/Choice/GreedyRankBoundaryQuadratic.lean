module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBoundaryStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelCubeKernel
import Mathlib.Tactic

@[expose] public section

/-! # The signed quadratic cancellation on a Boolean cube -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankBoundary

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

open RankPanel.Cube (toggle toggle_self toggle_ne toggle_toggle same_half)

variable {I : Type*} [DecidableEq I]

/-- An alternating table reverses sign along every cube edge. -/
def Alternating (H : (I → Bool) → ℝ) : Prop :=
  ∀ i z, H (toggle i z) = -H z

/-- Coordinate difference from a word to its neighbour. -/
def diff (i : I) (F : (I → Bool) → ℝ) (z : I → Bool) : ℝ :=
  F z - F (toggle i z)

/-- Discrete affineness. A coordinate difference depends only on the
bit being flipped. -/
def Flat (F : (I → Bool) → ℝ) : Prop :=
  ∀ i j : I, j ≠ i → ∀ z, diff i F (toggle j z) = diff i F z

variable {H D F : (I → Bool) → ℝ}

/-- Dividing a square-cancelling table by a nonzero alternating
table gives an affine function on the cube. -/
theorem flat_ratio (flip : Alternating H) (live : ∀ z, H z ≠ 0)
    (sq : ∀ i j : I, j ≠ i → ∀ z, D z + D (toggle i z) +
      (D (toggle j z) + D (toggle i (toggle j z))) = 0) :
    Flat (fun z => D z / H z) := by
  intro i j ne z
  simp only [diff,flip i,flip j,neg_neg]
  field_simp [live z]
  linarith only [sq i j ne z]

private theorem quadratic_second (flat : Flat F) (i j : I) (ne : j ≠ i)
    (z : I → Bool) :
    diff j (diff i (fun w => F w * (F w - 1))) z = 2 * diff i F z * diff j F z := by
  have e := flat i j ne z
  simp only [diff] at *
  rw [show F (toggle i (toggle j z)) = F (toggle j z) - F z + F (toggle i z)
    by linarith only [e]]
  ring

variable [Fintype I]

private theorem weighted_diff (flip : Alternating H) (i : I)
    (U : (I → Bool) → ℝ) :
    (∑ z, H z * diff i U z) = 2 * ∑ z, H z * U z := by
  let e : Equiv.Perm (I → Bool) := ⟨toggle i,toggle i,fun z => toggle_toggle z i,
    fun z => toggle_toggle z i⟩
  have h : (∑ z, H z * U (toggle i z)) = ∑ z, -(H z * U z) := by
    apply Fintype.sum_equiv e
    intro z
    change H z * U (toggle i z) = -(H (toggle i z) * U (toggle i z))
    rw [flip,neg_mul,neg_neg]
  simp only [diff,mul_sub,sum_sub_distrib,h,sum_neg_distrib]
  ring

/-- The sums of f(f-1) agree on both parity classes. In finite-difference
form, three distinct derivatives annihilate a quadratic. -/
theorem quadratic_sum (size : 3 ≤ Fintype.card I) (flip : Alternating H)
    (flat : Flat F) : (∑ z, H z * (F z * (F z - 1))) = 0 := by
  have ne : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by
    rw [card_erase_of_mem hi,card_univ]; omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((univ.erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,card_univ]; omega)
  let U := fun z => F z * (F z - 1)
  have zero : (∑ z, H z * diff k (diff j (diff i U)) z) = 0 := by
    refine sum_eq_zero fun z _ => ?_
    change H z * (diff j (diff i U) z - diff j (diff i U) (toggle k z)) = 0
    have d := quadratic_second flat i j (mem_erase.mp hj).1
    rw [d,d,flat i k (mem_erase.mp (mem_erase.mp hk).2).1,
      flat j k (mem_erase.mp hk).1,sub_self,mul_zero]
  rw [weighted_diff flip,weighted_diff flip,weighted_diff flip] at zero
  unfold U at zero
  linarith only [zero]

/-- If f lies in [0,1] on the negative cells and outside its interior
on positive cells, the signed quadratic forces f to be Boolean. -/
theorem quadratic_binary (size : 3 ≤ Fintype.card I) (flip : Alternating H)
    (live : ∀ z, H z ≠ 0) (flat : Flat F)
    (nonneg : ∀ z, 0 ≤ H z * (F z * (F z - 1))) :
    ∀ z, F z = 0 ∨ F z = 1 := by
  intro z
  have h := (sum_eq_zero_iff_of_nonneg (fun w _ => nonneg w)).mp
    (quadratic_sum size flip flat) z (mem_univ z)
  simpa only [mul_eq_zero,live z,false_or,sub_eq_zero] using h

end RankingsWithoutFrequencies.Foundations.Choice.RankBoundary

end
