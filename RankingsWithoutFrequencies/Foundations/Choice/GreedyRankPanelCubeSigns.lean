module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelCubeStatement
import Mathlib.Tactic

@[expose] public section

/-! # The orthogonal signs of binary comparison panels -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPanel.Cube

open RankingsWithoutFrequencies.Foundations.Decision RankingsWithoutFrequencies.Foundations.Probability
open Finset

variable {I : Type*}

@[simp] theorem opposite_apply (x : I → Bool) (i : I) : opposite x i = !x i := by
  simp [opposite,flipAt]

@[simp] theorem opposite_opposite (x : I → Bool) : opposite (opposite x) = x := by
  ext
  simp

variable [DecidableEq I]

@[simp] theorem toggle_self (x : I → Bool) (i : I) : toggle i x i = !x i := by
  simp [toggle,flipAt]

theorem toggle_ne {j k : I} (h : k ≠ j) (x : I → Bool) : toggle j x k = x k := by
  simp [toggle,flipAt,h]

@[simp] theorem toggle_toggle (x : I → Bool) (i : I) : toggle i (toggle i x) = x := by
  ext k
  by_cases h : k = i
  · subst k; simp
  simp [toggle_ne h]

theorem toggle_opposite (x : I → Bool) (i : I) :
    toggle i (opposite x) = opposite (toggle i x) := by
  ext k
  by_cases h : k = i
  · subst k; simp
  simp [toggle_ne h]

variable [Fintype I]

theorem character_sign (i : I) (x : I → Bool) :
    character i x = 1 ∨ character i x = -1 := by
  apply sq_eq_one_iff.mp
  simp [character,← prod_pow,boolSign_sq]

theorem character_toggle_same (i : I) (x : I → Bool) : character i (toggle i x) = character i x :=
  prod_congr rfl fun k hk => by rw [toggle_ne (mem_erase.mp hk).1]

theorem character_toggle {i j : I} (h : j ≠ i) (x : I → Bool) :
    character i (toggle j x) = -character i x := by
  let S := univ.erase i
  have mem : j ∈ S := mem_erase.mpr ⟨h,mem_univ _⟩
  have split (y : I → Bool) :
      character i y = boolSign (y j) * ∏ k ∈ S.erase j, boolSign (y k) :=
    (mul_prod_erase _ (fun k => (boolSign (y k) : ℝ)) mem).symm
  rw [split,split,toggle_self,boolSign_not,neg_mul]
  congr 2
  exact prod_congr rfl fun k hk => by rw [toggle_ne (mem_erase.mp hk).1]

/-- The sign on the omitted complement is even under reversal. -/
theorem character_opposite (odd : Odd (Fintype.card I)) (i : I) (x : I → Bool) :
    character i (opposite x) = character i x := by
  obtain ⟨n,hn⟩ := odd
  simp [character,boolSign_not,prod_neg,card_erase_of_mem,hn,pow_mul]

theorem cancel_involution {X : Type*} [Fintype X] {p f : X → ℝ} {e : X → X}
    (inv : Function.Involutive e) (same : ∀ x, p (e x) = p x)
    (neg : ∀ x, f (e x) = -f x) : expectation p f = 0 := by
  have h : ∑ x, p x * f x = ∑ x, -(p x * f x) := by
    refine Fintype.sum_equiv (⟨e,e,inv,inv⟩ : Equiv.Perm X) _ _ fun x => ?_
    change p x * f x = -(p (e x) * f (e x))
    simp [same,neg]
  rw [sum_neg_distrib] at h
  unfold expectation
  linarith

theorem character_frame [Nontrivial I] :
    OrthogonalSigns (uniformVec (I → Bool)) character := by
  refine ⟨isProbVec_uniformVec,character_sign,?_,?_⟩
  · intro i
    obtain ⟨j,h⟩ := exists_ne i
    exact cancel_involution (e := toggle j) (fun x => toggle_toggle x j) (fun _ => rfl)
      (character_toggle h)
  intro i j h
  exact cancel_involution (e := toggle i) (fun x => toggle_toggle x i) (fun _ => rfl)
    (fun x => by simp [character_toggle_same,character_toggle h])

theorem symmetric_fair {p : (I → Bool) → ℝ} (h : Symmetric p) : Fair p :=
  ⟨h.1,fun i => cancel_involution opposite_opposite h.2 (fun x => by simp [boolSign_not])⟩

end RankingsWithoutFrequencies.Foundations.Choice.RankPanel.Cube
