module

public import RankingsWithoutFrequencies.Foundations.Decision.Expectation
public import RankingsWithoutFrequencies.Foundations.Probability.ProductUpdate
public import RankingsWithoutFrequencies.Foundations.Probability.TotalVariationTests

@[expose] public section

/-! # Fixing independent bits by conditional expectation

Assign each coordinate in order to the value with the smaller expectation
of a given cost, breaking ties in favor of true. Already assigned coordinates
have probability zero or one. No running-time bound is needed.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.PivotSelection

open Finset Function
open RankingsWithoutFrequencies.Foundations.Decision
open RankingsWithoutFrequencies.Foundations.Probability

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The mean cost is affine in any single Bernoulli parameter. -/
theorem mean_affine (d : α → ℝ) (f : (α → Bool) → ℝ) (a : α) :
    expectation (tensor fun j => bernoulliVec (d j)) f =
      d a * expectation (tensor fun j => bernoulliVec (update d a 1 j)) f +
      (1-d a) * expectation (tensor fun j => bernoulliVec (update d a 0 j)) f := by
  simp only [expectation, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he := eventMass_bernoulli_update d a (d a) {x}
  rw [update_eq_self, eventMass_singleton] at he
  rw [he, ← eventMass_singleton (tensor fun j => bernoulliVec (update d a 1 j)) x,
    ← eventMass_singleton (tensor fun j => bernoulliVec (update d a 0 j)) x,
    eventMass_bernoulli_update, eventMass_bernoulli_update]
  ring

/-- Fix one bit to the endpoint with the smaller remaining mean cost. -/
noncomputable def setBit (f : (α → Bool) → ℝ) (d : α → ℝ) (a : α) : α → ℝ :=
  if expectation (tensor fun j => bernoulliVec (update d a 1 j)) f ≤
      expectation (tensor fun j => bernoulliVec (update d a 0 j)) f then
    update d a 1
  else update d a 0

theorem setBit_le (f : (α → Bool) → ℝ) {d : α → ℝ} (a : α)
    (ha : 0 ≤ d a ∧ d a ≤ 1) :
    expectation (tensor fun j => bernoulliVec (setBit f d a j)) f ≤
      expectation (tensor fun j => bernoulliVec (d j)) f := by
  rw [mean_affine d f a]
  unfold setBit
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha.2)]
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.1]

/-- Assign the listed coordinates in order, leaving the others unchanged. -/
noncomputable def fixBits (f : (α → Bool) → ℝ) (d : α → ℝ) : List α → (α → ℝ)
  | [] => d
  | a :: L => fixBits f (setBit f d a) L

theorem fixBits_le (f : (α → Bool) → ℝ) {d : α → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1)
    (L : List α) :
    expectation (tensor fun j => bernoulliVec (fixBits f d L j)) f ≤
      expectation (tensor fun j => bernoulliVec (d j)) f := by
  induction L generalizing d with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [fixBits]
    refine (ih ?_).trans (setBit_le f a (hd a))
    intro j
    by_cases hj : j = a
    · subst j
      unfold setBit
      split <;> simp
    · unfold setBit
      split <;> simpa only [update_of_ne hj] using hd j

theorem fixBits_binary (f : (α → Bool) → ℝ) (d : α → ℝ) (L : List α) (j : α)
    (hj : j ∈ L ∨ d j = 0 ∨ d j = 1) :
    fixBits f d L j = 0 ∨ fixBits f d L j = 1 := by
  induction L generalizing d with
  | nil => simpa only [List.not_mem_nil, false_or, fixBits] using hj
  | cons a L ih =>
    rw [fixBits]
    apply ih
    by_cases h : j = a
    · subst j
      unfold setBit
      split <;> simp
    · simp only [List.mem_cons, h, false_or] at hj
      unfold setBit
      split <;> simpa only [update_of_ne h] using hj

/-- Read success probabilities equal to zero or one as a bit vector. -/
noncomputable def bits (d : α → ℝ) : α → Bool := fun j => decide (d j = 1)

theorem mean_binary (f : (α → Bool) → ℝ) {d : α → ℝ} (hd : ∀ j, d j = 0 ∨ d j = 1) :
    expectation (tensor fun j => bernoulliVec (d j)) f = f (bits d) := by
  rw [expectation, sum_eq_single (bits d)]
  · have he : tensor (fun j => bernoulliVec (d j)) (bits d) = 1 := by
      refine prod_eq_one fun j _ => ?_
      rcases hd j with h | h <;> simp [bernoulliVec, bits, h]
    rw [he, one_mul]
  · intro x _ hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have hz : bernoulliVec (d j) (x j) = 0 := by
      rcases hd j with h | h <;> cases hv : x j <;>
        simp [bits, h, hv, bernoulliVec] at hj ⊢
    rw [tensor, prod_eq_zero (mem_univ j) hz, zero_mul]
  · simp

/-- Assigning all coordinates deterministically gives a cost at most the
initial product mean, for any ordering that covers the coordinates. -/
theorem fixing_le_mean (f : (α → Bool) → ℝ) {d : α → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1)
    {L : List α} (hL : ∀ j, j ∈ L) :
    f (bits (fixBits f d L)) ≤ expectation (tensor fun j => bernoulliVec (d j)) f := by
  have h := fixBits_le f hd L
  rw [mean_binary f (fun j => fixBits_binary f d L j (Or.inl (hL j)))] at h
  exact h

end RankingsWithoutFrequencies.Foundations.Choice.PivotSelection
