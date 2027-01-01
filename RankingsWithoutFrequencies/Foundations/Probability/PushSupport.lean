module

public import RankingsWithoutFrequencies.Foundations.Probability.Coupling

@[expose] public section

/-! # Support of a pushed-forward mass

For nonnegative finite masses `p` on `X` and a map `f : X → A`, every point mass is at
most the mass of its image cell (`le_pushMass_apply`), a cell has positive pushed mass
exactly when some point of positive mass maps into it (`pushMass_apply_pos_iff`), and
so the support of `pushMass f p` is the image of the support of `p` and is no larger
(`card_filter_pushMass_pos_le`).
-/

namespace RankingsWithoutFrequencies.Foundations.Probability

open Finset

variable {X A : Type*} [Fintype X] [DecidableEq A]

/-- Every point mass is at most the pushed mass of its image cell. -/
theorem le_pushMass_apply {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → A) (x : X) :
    p x ≤ pushMass f p (f x) := by
  simpa [pushMass] using
    (single_le_sum (s := (univ : Finset X)) (f := fun i => if f i = f x then p i else 0)
      (fun i _ => by split <;> simp [hp i]) (mem_univ x))

/-- A cell has positive pushed mass exactly when a point of positive mass maps into it. -/
theorem pushMass_apply_pos_iff {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → A) (a : A) :
    0 < pushMass f p a ↔ ∃ x, 0 < p x ∧ f x = a := by
  constructor
  · intro pos
    by_contra! no
    have eq (x : X) : (if f x = a then p x else 0) = 0 := by
      split
      next he => exact le_antisymm (not_lt.mp fun hx => no x hx he) (hp x)
      next => rfl
    simp [pushMass, eq] at pos
  · rintro ⟨x, hx, rfl⟩
    exact hx.trans_le (le_pushMass_apply hp f x)

/-- The support of a pushed-forward mass is no larger than the support of the mass. -/
theorem card_filter_pushMass_pos_le [Fintype A] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → A) :
    (univ.filter (fun a => 0 < pushMass f p a)).card ≤ (univ.filter (fun x => 0 < p x)).card := by
  classical
  have eq : univ.filter (fun a => 0 < pushMass f p a) = (univ.filter (fun x => 0 < p x)).image f := by
    ext a
    simp [pushMass_apply_pos_iff hp f a]
  rw [eq]
  exact card_image_le

end RankingsWithoutFrequencies.Foundations.Probability
