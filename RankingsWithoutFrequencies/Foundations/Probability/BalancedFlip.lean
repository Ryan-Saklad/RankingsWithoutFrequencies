module

public import RankingsWithoutFrequencies.Foundations.Probability.Bernoulli
public import RankingsWithoutFrequencies.Foundations.Probability.DrawnBy
public import RankingsWithoutFrequencies.Foundations.Choice.BitSign
import Mathlib.Tactic

/-! # Resampling signs by an involution

A state `x` stays fixed with probability `(1 + u x) / 2` and moves to its partner `T x`
otherwise. Equal masses crossing each edge in either direction preserve the law of
independent draws. For a statistic negated by `T` this gives a weighted random sign
with a known conditional mean.
-/

@[expose] public noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Probability

open Finset RankingsWithoutFrequencies.Foundations.Decision RankingsWithoutFrequencies.Foundations.Choice

variable {X I : Type*} {p : X → ℝ} {T : X → X} {u : X → ℝ}

/-- Detailed balance for a randomized flip along an involution. -/
structure BalancedFlip (p : X → ℝ) (T : X → X) (u : X → ℝ) : Prop where
  involutive : Function.Involutive T
  bound : ∀ x, |u x| ≤ 1
  balance : ∀ x, p x * (1 - u x) = p (T x) * (1 - u (T x))

/-- A sign, represented by a bit, with prescribed mean. -/
def signWeights (z : ℝ) : Bool → ℝ := bernoulliVec ((1 + z) / 2)

theorem isProbVec_signWeights {z : ℝ} (hz : |z| ≤ 1) : IsProbVec (signWeights z) :=
  isProbVec_bernoulliVec (by linarith [(abs_le.mp hz).1]) (by linarith [(abs_le.mp hz).2])

theorem expectation_signWeights (z : ℝ) :
    expectation (signWeights z) boolSign = z := by
  rw [expectation, Fintype.sum_bool]
  simp only [signWeights, bernoulliVec_apply_true, bernoulliVec_apply_false,
    boolSign_true, boolSign_false]
  ring

/-- A choice of which coordinates to keep and which to interchange. -/
def flipAt (T : X → X) (s : I → Bool) (x : I → X) (i : I) : X :=
  if s i then x i else T (x i)

namespace BalancedFlip

theorem flipAt_involutive (h : BalancedFlip p T u) (s : I → Bool) :
    Function.Involutive (flipAt T s) := by
  intro x
  funext i
  simp only [flipAt]
  split <;> simp [h.involutive _]

variable [Fintype X]

/-- For an antisymmetric statistic, replacing the sign by its conditional mean preserves
the overall expectation. -/
theorem expectation_mul (h : BalancedFlip p T u) {f : X → ℝ} (hf : ∀ x, f (T x) = -f x) :
    expectation p (fun x => u x * f x) = expectation p f := by
  let e : X ≃ X := ⟨T, T, h.involutive, h.involutive⟩
  let g (x : X) := p x * (1 - u x) * f x
  have ht : ∑ x, g x = ∑ x, -g x := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change g x = -g (T x)
    simp only [g, hf, ← h.balance x, mul_neg, neg_neg]
  rw [sum_neg_distrib] at ht
  have hg : ∑ x, g x = expectation p f - expectation p (fun x => u x * f x) := by
    rw [expectation, expectation, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by dsimp [g]; ring
  linarith

variable [Fintype I] [DecidableEq I]

/-- **Invariant sample law.** Draw the original sample and then decide independently at
each coordinate whether to keep it. The transformed sample has the original product law. -/
theorem expectation_flipAt (h : BalancedFlip p T u) (f : (I → X) → ℝ) :
    expectation (tensor fun _ : I => p) (fun x =>
      expectation (tensor fun i => signWeights (u (x i))) fun s => f (flipAt T s x)) =
    expectation (tensor fun _ : I => p) f := by
  have norm (x : I → X) :=
    (isProbVec_tensor fun i => isProbVec_signWeights (h.bound (x i))).sum_eq_one
  have weight (x : X) (b : Bool) :
      p x * signWeights (u x) b =
        p (if b then x else T x) * signWeights (u (if b then x else T x)) b := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, signWeights, bernoulliVec_apply_false]
      linarith only [h.balance x]
    · rfl
  have eq (x : I → X) (s : I → Bool) :
      tensor (fun _ : I => p) x * tensor (fun i => signWeights (u (x i))) s =
      tensor (fun _ : I => p) (flipAt T s x) *
        tensor (fun i => signWeights (u (flipAt T s x i))) s := by
    simp only [tensor, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => weight (x i) (s i)
  conv_rhs =>
    arg 2
    change fun x => f x
    ext x
    rw [← expectation_const_of_sum (norm x) (f x)]
  simp only [expectation, mul_sum, ← mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  let e : (I → X) ≃ (I → X) :=
    ⟨flipAt T s, flipAt T s, h.flipAt_involutive s, h.flipAt_involutive s⟩
  exact Fintype.sum_equiv e _ _ fun x => congrArg (· * f (flipAt T s x)) (eq x s)

end BalancedFlip

end RankingsWithoutFrequencies.Foundations.Probability
