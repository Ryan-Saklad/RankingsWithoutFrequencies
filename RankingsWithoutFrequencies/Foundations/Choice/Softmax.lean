module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import RankingsWithoutFrequencies.Foundations.Probability.Vector

/-!
# Softmax, log-sum-exp and exponential tilting

For a finite type `A` of alternatives and a score (logit) vector `s : A → ℝ`:

* `partition s = ∑ i, exp (s i)` is the partition function;
* `logSumExp s = log (partition s)`;
* `softmax s i = exp (s i) / partition s`;
* `maskedSoftmax S s` is softmax restricted to a finite menu `S`, zero off `S`;
* `tilt p e i = p i * exp (e i) / ∑ j, p j * exp (e j)` reweights a probability
  vector `p` by `exp e` and renormalises.

Softmax is `maskedSoftmax univ` and `tilt 1`, and tilting a softmax adds logits
(`tilt_softmax`). The basic facts are positivity, summing to one, logit inversion,
invariance under a common shift, permutation equivariance and the effect of a
temperature (`softmax_const_mul`). Log-sum-exp is monotone, `1`-Lipschitz for the sup norm
(`abs_logSumExp_sub_le`) and lies between `max s` (`le_logSumExp`) and `max s + log |A|`
(`logSumExp_le_add_log_card`).
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset Real
open RankingsWithoutFrequencies.Foundations.Probability (IsProbVec IsFullSupport)

noncomputable section

variable {A : Type*}

section Full

variable [Fintype A]

/-- The partition function `∑ i, exp (s i)` of a score vector. -/
def partition (s : A → ℝ) : ℝ := ∑ i, Real.exp (s i)

/-- Log-sum-exp, `log ∑ i, exp (s i)`, the log partition function. -/
def logSumExp (s : A → ℝ) : ℝ := Real.log (partition s)

/-- Softmax of a score vector: `softmax s i = exp (s i) / ∑ j, exp (s j)`. -/
def softmax (s : A → ℝ) (i : A) : ℝ := Real.exp (s i) / partition s

theorem partition_pos [Nonempty A] (s : A → ℝ) : 0 < partition s :=
  Finset.sum_pos (fun i _ => Real.exp_pos (s i)) Finset.univ_nonempty

theorem softmax_nonneg (s : A → ℝ) (i : A) : 0 ≤ softmax s i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem softmax_pos [Nonempty A] (s : A → ℝ) (i : A) : 0 < softmax s i :=
  div_pos (Real.exp_pos _) (partition_pos s)

theorem softmax_sum [Nonempty A] (s : A → ℝ) : ∑ i, softmax s i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (partition_pos s).ne'

theorem softmax_le_one [Nonempty A] (s : A → ℝ) (i : A) : softmax s i ≤ 1 := by
  rw [← softmax_sum s]
  exact Finset.single_le_sum (fun j _ => softmax_nonneg s j) (Finset.mem_univ i)

theorem log_softmax [Nonempty A] (s : A → ℝ) (i : A) :
    Real.log (softmax s i) = s i - Real.log (partition s) := by
  rw [softmax, Real.log_div (Real.exp_ne_zero _) (partition_pos s).ne', Real.log_exp]

theorem log_softmax_eq_sub_logSumExp [Nonempty A] (s : A → ℝ) (i : A) :
    Real.log (softmax s i) = s i - logSumExp s :=
  log_softmax s i

theorem softmax_eq_exp_sub [Nonempty A] (s : A → ℝ) (i : A) :
    softmax s i = Real.exp (s i - logSumExp s) := by
  rw [Real.exp_sub, logSumExp, Real.exp_log (partition_pos s), softmax]

/-- The logits of a strictly positive probability vector are recovered by softmax. -/
theorem softmax_log (p : A → ℝ) (hp : IsProbVec p) (pos : IsFullSupport p) :
    softmax (fun i => Real.log (p i)) = p := by
  have law := hp.sum_eq_one
  replace pos : ∀ i, 0 < p i := pos
  funext i
  simp [softmax, partition, Real.exp_log (pos _), law]

/-- Log-odds under softmax are logit differences. -/
theorem logit_inversion [Nonempty A] (s : A → ℝ) (i j : A) :
    Real.log (softmax s i / softmax s j) = s i - s j := by
  rw [Real.log_div (softmax_pos s i).ne' (softmax_pos s j).ne', log_softmax, log_softmax]
  ring

theorem partition_add_const (s : A → ℝ) (c : ℝ) :
    partition (fun i => s i + c) = partition s * Real.exp c := by
  simp only [partition, Real.exp_add, Finset.sum_mul]

theorem logSumExp_add_const [Nonempty A] (s : A → ℝ) (c : ℝ) :
    logSumExp (fun i => s i + c) = logSumExp s + c := by
  rw [logSumExp, logSumExp, partition_add_const,
    Real.log_mul (partition_pos s).ne' (Real.exp_ne_zero c), Real.log_exp]


/-- Log-sum-exp is monotone in the scores. -/
theorem logSumExp_mono [Nonempty A] {s t : A → ℝ} (h : ∀ i, s i ≤ t i) :
    logSumExp s ≤ logSumExp t :=
  Real.log_le_log (partition_pos s)
    (sum_le_sum fun i _ => Real.exp_le_exp.mpr (h i))

/-- Raising every score by at most `η` raises log-sum-exp by at most `η`. -/
theorem logSumExp_le_add_of_le [Nonempty A] {s t : A → ℝ} {η : ℝ}
    (h : ∀ i, s i ≤ t i + η) : logSumExp s ≤ logSumExp t + η :=
  (logSumExp_mono (t := fun i => t i + η) h).trans_eq (logSumExp_add_const t η)

open Set in
/-- If the score change lies in `[l, u]`, so does the change of log-sum-exp. -/
theorem logSumExp_sub_mem_Icc [Nonempty A] {s t : A → ℝ} {l u : ℝ}
    (h : ∀ i, t i - s i ∈ Icc l u) : logSumExp t - logSumExp s ∈ Icc l u := by
  constructor
  · have := logSumExp_le_add_of_le (s := s) (t := t) (η := -l)
      (fun i => by linarith [(h i).1])
    linarith
  · have := logSumExp_le_add_of_le (s := t) (t := s) (η := u)
      (fun i => by linarith [(h i).2])
    linarith

/-- Log-sum-exp is `1`-Lipschitz for the sup norm. -/
theorem abs_logSumExp_sub_le [Nonempty A] {s t : A → ℝ} {η : ℝ}
    (h : ∀ i, |t i - s i| ≤ η) : |logSumExp t - logSumExp s| ≤ η := by
  have hm := logSumExp_sub_mem_Icc (s := s) (t := t) (fun i => abs_le.mp (h i))
  exact abs_le.mpr hm

/-- Every score lies below log-sum-exp. -/
theorem le_logSumExp (s : A → ℝ) (i : A) : s i ≤ logSumExp s := by
  have : Nonempty A := ⟨i⟩
  rw [logSumExp, Real.le_log_iff_exp_le (partition_pos s)]
  exact single_le_sum (fun j _ => (Real.exp_pos (s j)).le) (mem_univ i)

/-- Log-sum-exp exceeds an upper bound of the scores by at most `log |A|`. -/
theorem logSumExp_le_add_log_card [Nonempty A] {s : A → ℝ} {M : ℝ} (h : ∀ i, s i ≤ M) :
    logSumExp s ≤ M + Real.log (Fintype.card A) := by
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  rw [logSumExp, Real.log_le_iff_le_exp (partition_pos s), Real.exp_add,
    Real.exp_log hn, partition]
  calc
    ∑ i, Real.exp (s i) ≤ ∑ _i : A, Real.exp M :=
      sum_le_sum fun i _ => Real.exp_le_exp.mpr (h i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- Log-sum-exp of a constant score vector. -/
theorem logSumExp_const [Nonempty A] (c : ℝ) :
    logSumExp (fun _ : A => c) = c + Real.log (Fintype.card A) := by
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  rw [logSumExp, partition, sum_const, card_univ, nsmul_eq_mul,
    Real.log_mul hn.ne' (Real.exp_ne_zero c), Real.log_exp, add_comm]

/-- Log-sum-exp of the zero score vector is `log |A|`. -/
theorem logSumExp_zero [Nonempty A] : logSumExp (0 : A → ℝ) = Real.log (Fintype.card A) := by
  have := logSumExp_const (A := A) 0
  rw [zero_add] at this
  exact this

/-- Softmax is invariant under adding a common constant to every score. -/
theorem softmax_add_const (s : A → ℝ) (c : ℝ) :
    softmax (fun i => s i + c) = softmax s := by
  funext i
  simp only [softmax, partition_add_const, Real.exp_add]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Softmax commutes with relabelling the alternatives. -/
theorem softmax_comp_equiv {B : Type*} [Fintype B] (e : B ≃ A) (s : A → ℝ) (i : B) :
    softmax (s ∘ e) i = softmax s (e i) := by
  simp only [softmax, partition, Function.comp_apply]
  rw [Equiv.sum_comp e (fun j => Real.exp (s j))]

/-- Two score vectors have the same softmax exactly when they differ by a constant. -/
theorem softmax_eq_softmax_iff [Nonempty A] (s t : A → ℝ) :
    softmax s = softmax t ↔ ∃ c, ∀ i, s i = t i + c := by
  constructor
  · intro h
    refine ⟨Real.log (partition s) - Real.log (partition t), fun i => ?_⟩
    have := congrArg Real.log (congrFun h i)
    rw [log_softmax, log_softmax] at this
    linarith
  · rintro ⟨c, hc⟩
    rw [show s = fun i => t i + c from funext hc, softmax_add_const]

/-- Temperature. Multiplying every score by `β` (an inverse temperature) raises the
softmax probabilities to the power `β` and renormalises. -/
theorem softmax_const_mul [Nonempty A] (β : ℝ) (s : A → ℝ) (i : A) :
    softmax (fun j => β * s j) i = softmax s i ^ β / ∑ j, softmax s j ^ β := by
  have pw (j : A) : softmax s j ^ β = Real.exp (β * s j) * Real.exp (-(β * logSumExp s)) := by
    rw [Real.rpow_def_of_pos (softmax_pos s j), log_softmax_eq_sub_logSumExp, ← Real.exp_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun j _ => pw j, ← Finset.sum_mul, pw i,
    mul_div_mul_right _ _ (Real.exp_ne_zero _)]
  rfl

end Full

section Masked

variable [DecidableEq A]

/-- Softmax restricted to a finite menu `S`: proportional to `exp (s i)` on `S` and zero
off `S`. -/
def maskedSoftmax (S : Finset A) (s : A → ℝ) (i : A) : ℝ :=
  if i ∈ S then Real.exp (s i) / ∑ j ∈ S, Real.exp (s j) else 0

theorem maskedSoftmax_of_mem {S : Finset A} (s : A → ℝ) {i : A} (hi : i ∈ S) :
    maskedSoftmax S s i = Real.exp (s i) / ∑ j ∈ S, Real.exp (s j) := ite_eq_left hi

theorem maskedSoftmax_of_not_mem {S : Finset A} (s : A → ℝ) {i : A} (hi : i ∉ S) :
    maskedSoftmax S s i = 0 := ite_eq_right hi

omit [DecidableEq A] in
theorem maskedSoftmax_denom_pos {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) :
    0 < ∑ j ∈ S, Real.exp (s j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ne

theorem maskedSoftmax_nonneg (S : Finset A) (s : A → ℝ) (i : A) : 0 ≤ maskedSoftmax S s i := by
  unfold maskedSoftmax
  split
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

theorem maskedSoftmax_pos_iff {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) (i : A) :
    0 < maskedSoftmax S s i ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · simp only [maskedSoftmax, hi, ite_true, iff_true]
    exact div_pos (Real.exp_pos _) (maskedSoftmax_denom_pos s ne)
  · simp [maskedSoftmax, hi]

theorem maskedSoftmax_sum [Fintype A] {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) :
    ∑ i, maskedSoftmax S s i = 1 := by
  simp only [maskedSoftmax, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
    div_self (maskedSoftmax_denom_pos s ne).ne']

theorem log_maskedSoftmax {S : Finset A} (s : A → ℝ) (ne : S.Nonempty) {i : A} (hi : i ∈ S) :
    Real.log (maskedSoftmax S s i) = s i - Real.log (∑ j ∈ S, Real.exp (s j)) := by
  rw [maskedSoftmax_of_mem s hi,
    Real.log_div (Real.exp_ne_zero _) (maskedSoftmax_denom_pos s ne).ne', Real.log_exp]

theorem maskedSoftmax_add_const (S : Finset A) (s : A → ℝ) (c : ℝ) :
    maskedSoftmax S (fun i => s i + c) = maskedSoftmax S s := by
  funext i
  unfold maskedSoftmax
  split
  · simp only [Real.exp_add, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (Real.exp_ne_zero c)
  · rfl

/-- On the full menu, masked softmax is softmax. -/
theorem maskedSoftmax_univ [Fintype A] (s : A → ℝ) : maskedSoftmax Finset.univ s = softmax s := by
  funext i
  simp [maskedSoftmax, softmax, partition]

/-- Masked softmax only reads the scores on the menu. -/
theorem maskedSoftmax_congr {S : Finset A} {s t : A → ℝ} (h : ∀ i ∈ S, s i = t i) :
    maskedSoftmax S s = maskedSoftmax S t := by
  funext i
  unfold maskedSoftmax
  split
  · next hi => rw [h i hi, Finset.sum_congr rfl fun j hj => by rw [h j hj]]
  · rfl

/-- Masked softmax on a menu is softmax on the subtype of the menu. -/
theorem maskedSoftmax_subtype (S : Finset A) (s : A → ℝ) (i : S) :
    maskedSoftmax S s i = softmax (fun j : S => s j) i := by
  rw [maskedSoftmax_of_mem s i.2, softmax, partition]
  congr 1
  exact (Finset.sum_coe_sort S fun j => Real.exp (s j)).symm

end Masked

section Tilt

variable [Fintype A]

/-- Exponential tilting of a weight vector `p` by an additive logit edit `e`:
`tilt p e i = p i * exp (e i) / ∑ j, p j * exp (e j)`. Entries with `p i = 0` stay zero. -/
def tilt (p e : A → ℝ) (i : A) : ℝ :=
  p i * (Real.exp (e i) / ∑ j, p j * Real.exp (e j))

/-- Softmax is the tilt of the all-ones weight vector. -/
theorem tilt_one (s : A → ℝ) : tilt (fun _ => 1) s = softmax s := by
  funext i
  simp [tilt, softmax, partition]

/-- Tilting a softmax adds the edit to the logits. -/
theorem tilt_softmax [Nonempty A] (s e : A → ℝ) : tilt (softmax s) e = softmax (s + e) := by
  funext i
  have hz := partition_pos s
  simp only [tilt, softmax, partition, Pi.add_apply, Real.exp_add]
  rw [← partition]
  have hs : ∑ j, Real.exp (s j) / partition s * Real.exp (e j) =
      (∑ j, Real.exp (s j) * Real.exp (e j)) / partition s := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
  have hw : 0 < ∑ j, Real.exp (s j) * Real.exp (e j) :=
    Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  rw [hs]
  field_simp

end Tilt

end

end RankingsWithoutFrequencies.Foundations.Choice
