module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBoundaryQuadratic
import Mathlib.Tactic

@[expose] public section

/-! # Alternating differences and Boolean affine functions -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankBoundary

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

open RankPanel.Cube (toggle toggle_self toggle_ne toggle_toggle same_half character character_toggle_same)
open RankPairParity (signs signs_sq)
variable {I : Type*} [DecidableEq I] [Fintype I] [Nonempty I]

theorem connected {f : (I → Bool) → ℝ} (step : ∀ i z, f (toggle i z) = f z)
    (x y : I → Bool) : f x = f y := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have half := same_half (i := i) (g := f) (fun j _ => step j)
  by_cases eq : x i = y i
  · exact half x y eq
  rw [← step i x]
  refine half _ y ?_
  rw [toggle_self]
  cases hx : x i <;> cases hy : y i <;> simp_all

omit [Nonempty I] in
theorem product_flip : Alternating (signs (univ : Finset I)) := by
  intro j x
  have split (w : I → Bool) : signs univ w = boolSign (w j) * character j w :=
    (mul_prod_erase _ (fun i => (boolSign (w i) : ℝ)) (mem_univ j)).symm
  rw [split, split, toggle_self, boolSign_not, neg_mul, character_toggle_same]

variable {H : (I → Bool) → ℝ}

/-- Any alternating function is proportional to the product character. -/
theorem Alternating.proportional (flip : Alternating H) (phase : Bool) :
    ∃ c : ℝ, ∀ z, H z = c * (boolSign phase * signs univ z) := by
  let w := fun z : I → Bool => boolSign phase * signs univ z
  have step (i z) : H (toggle i z) * w (toggle i z) = H z * w z := by
    simp only [flip i z,w,product_flip i z,mul_neg,neg_mul,neg_neg]
  let u : I → Bool := fun _ => true
  refine ⟨H u * w u,fun z => ?_⟩
  rw [connected (f := fun x => H x * w x) step u z]
  change H z = H z * w z * w z
  rw [mul_assoc,← pow_two,show w z ^ 2 = 1 by simp only [w,mul_pow,signs_sq,boolSign_sq,one_mul],mul_one]

theorem Alternating.shape (flip : Alternating H) (top : H (fun _ => true) ≠ 0) :
    ∃ (c : ℝ) (phase : Bool), 0 < c ∧ ∀ z, H z = c * (boolSign phase * signs univ z) := by
  obtain ⟨c,e⟩ := flip.proportional true
  have nz : c ≠ 0 := by intro h; apply top; rw [e,h,zero_mul]
  rcases lt_or_gt_of_ne nz with neg|pos
  · refine ⟨-c,false,neg_pos.mpr neg,fun z => ?_⟩
    rw [e]
    simp
  exact ⟨c,true,pos,e⟩

theorem Alternating.live (flip : Alternating H) (top : H (fun _ => true) ≠ 0) :
    ∀ z, H z ≠ 0 := by
  obtain ⟨c,e⟩ := flip.proportional true
  have nz : c ≠ 0 := by intro h; apply top; rw [e,h,zero_mul]
  intro z
  rcases sq_eq_one_iff.mp (signs_sq univ z) with a|a <;> simp [e z,a,nz]

/-- Exactly half the cells have positive mass. -/
theorem Alternating.card_positive (flip : Alternating H) (live : ∀ z, H z ≠ 0) :
    2 * (univ.filter fun z => 0 < H z).card = 2 ^ Fintype.card I := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let S := univ.filter fun z => 0 < H z
  have image : S.image (toggle i) = Sᶜ := by
    ext z
    have mem : z ∈ Sᶜ ↔ 0 < H (toggle i z) := by
      simp [S,flip i z,le_iff_lt_or_eq,live z]
    rw [mem]
    exact ⟨fun h => by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      rwa [toggle_toggle,← show u ∈ S ↔ 0 < H u by simp [S]],
      fun h => mem_image.mpr ⟨toggle i z,mem_filter.mpr ⟨mem_univ _,h⟩,toggle_toggle z i⟩⟩
  have same := card_image_of_injective S
    (show Function.Injective (toggle (I := I) i) from
      (show Function.Involutive (toggle i) from fun z => toggle_toggle z i).injective)
  rw [image] at same
  have h := card_add_card_compl S
  rw [same,Fintype.card_fun,Fintype.card_bool,← two_mul] at h
  exact h

end RankingsWithoutFrequencies.Foundations.Choice.RankBoundary

end
