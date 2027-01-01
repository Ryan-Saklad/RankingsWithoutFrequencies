module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelCubeSymm
import Mathlib.Tactic

@[expose] public section

/-! # Recovering the single missing direction from the histograms -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPanel.Cube

open RankingsWithoutFrequencies.Foundations.Probability
open Finset

variable {I : Type*} [DecidableEq I] [Fintype I]

private theorem bool_flip {a b : Bool} (ne : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- All words with the same i-th entry are connected by the available
single-coordinate flips. -/
theorem same_half {i : I} {g : (I → Bool) → ℝ}
    (step : ∀ j, j ≠ i → ∀ x, g (toggle j x) = g x) (x y : I → Bool)
    (same : x i = y i) : g x = g y := by
  have walk (s : Finset I) (x : I → Bool) (same : x i = y i)
      (rest : ∀ k, k ∉ s → x k = y k) : g x = g y := by
    induction s using Finset.induction_on generalizing x with
    | empty => rw [show x = y from funext (fun k => rest k (by simp))]
    | @insert j s _ ih =>
      by_cases eq : x j = y j
      · apply ih x same
        intro k hk
        by_cases e : k = j
        · exact e.symm ▸ eq
        exact rest k (by simp [e,hk])
      have ne : j ≠ i := by intro e; subst j; exact eq same
      rw [← step j ne x]
      apply ih _ ((toggle_ne ne.symm x).trans same)
      intro k hk
      by_cases e : k = j
      · subst k; rw [toggle_self]; exact bool_flip eq
      rw [toggle_ne e,rest k (by simp [e,hk])]
  exact walk univ x same (by simp)

omit [Fintype I] in
/-- A perturbation invisible in the available histograms reverses sign
on each available edge of the cube. -/
theorem kernel_toggle {i : I} {z : (I → Bool) → ℝ} (zero : report i z = 0)
    (j : I) (ne : j ≠ i) (x : I → Bool) : z (toggle j x) = -z x := by
  have eq := congrFun (congrFun zero j) x
  change (if j = i then 0 else z x + z (toggle j x)) = 0 at eq
  rw [ite_eq_right_iff.mpr (fun h => (ne h).elim)] at eq
  linarith

/-- Dividing by the missing sign makes an invisible perturbation constant
on each half of the cube. This does not require reversal symmetry. -/
theorem kernel_half {i : I} {z : (I → Bool) → ℝ} (zero : report i z = 0)
    (x y : I → Bool) (same : x i = y i) :
    z x * character i x = z y * character i y := by
  apply same_half (i := i) (g := fun u => z u * character i u) _ _ _ same
  intro j ne u
  rw [kernel_toggle zero j ne,character_toggle ne,neg_mul_neg]

/-- Reversal identifies the two constants when there are an odd number
of comparisons. Thus the auxiliary full-simplex experiment loses
precisely the product of all signs except the omitted one. -/
theorem augmented_kernel (odd : Odd (Fintype.card I)) (i : I) :
    MissingLine (uniformVec (I → Bool)) (character i) (augmented i) := by
  intro z _
  constructor
  · intro zero
    have rep : report i z = 0 := congrArg Prod.fst zero
    have sym : z = symmLaw I z := sub_eq_zero.mp (congrArg Prod.snd zero)
    have opp (x : I → Bool) : z (opposite x) = z x := by
      calc
        _ = symmLaw I z (opposite x) := congrFun sym _
        _ = _ := (symmLaw_opposite z x).trans (congrFun sym x).symm
    let y := fun _ : I => true
    let c := z y * character i y
    have const (x : I → Bool) : c = z x * character i x := by
      by_cases eq : y i = x i
      · exact kernel_half rep y x eq
      have h := kernel_half rep (opposite y) x (by rw [opposite_apply]; exact bool_flip eq)
      rw [opp,character_opposite odd] at h
      exact h
    refine ⟨c * (Fintype.card (I → Bool) : ℝ),?_⟩
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,uniformVec_apply,const x]
    have n : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by positivity
    field_simp
    rcases character_sign i x with h|h <;> simp [h]
  rintro ⟨t,rfl⟩
  let w := uniformVec (I → Bool) * character i
  have rep : report i w = 0 := by
    ext j x
    change (if j = i then 0 else w x + w (toggle j x)) = 0
    split
    · rfl
    next h => simp [w,character_toggle h]
  have sym : symmLaw I w = w := by
    ext x
    simp only [w,symmLaw_apply,Pi.mul_apply,uniformVec_apply,character_opposite odd]
    ring
  have vanish : augmented i w = 0 := Prod.ext rep (sub_eq_zero.mpr sym.symm)
  rw [map_smul,vanish,smul_zero]

theorem agree_response (odd : Odd (Fintype.card I)) (i : I) :
    agree I (uniformVec (I → Bool) * character i) = 2 / (2:ℝ)^Fintype.card I := by
  let w := uniformVec (I → Bool) * character i
  change w (fun _ => true) + w (fun _ => false) = _
  have flip : (fun _ : I => false) = opposite (fun _ => true) := by ext; simp
  rw [flip]
  simp only [w,Pi.mul_apply,uniformVec_apply,character_opposite odd]
  simp [character]
  ring

end RankingsWithoutFrequencies.Foundations.Choice.RankPanel.Cube
