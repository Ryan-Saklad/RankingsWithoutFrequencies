module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

@[expose] public section

/-! # A finite maximum principle for dyadic deficits

At dyadic scale `2 ^ k`, the deficit is the gap `U - F k` between the
unrestricted flow and the flow carried by paths rounded to that scale.
The argument only uses the values of the profile at integral indices.
Once a zero of the profile is reached, the last deficit already pays for
the entire geometric tail.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

private theorem dyadic_deficit_tail (r U : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (N : ℕ) (V : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hdef : ∀ j, U - V j ≤ r ^ j * A) (hz : V N = 0) :
    U ≤ (∑ d ∈ range N, V (d + 1) / 2 ^ (d + 1)) + r / (2 - r) * A := by
  have hr' : 0 < r := by linarith
  have hden : 0 < 2 - r := by linarith
  induction N generalizing V A with
  | zero =>
    have h := hdef 0
    simp only [hz, sub_zero, pow_zero, one_mul] at h
    simp only [range_zero, sum_empty, zero_add]
    exact h.trans (le_mul_of_one_le_left hA ((le_div_iff₀ hden).2 (by linarith)))
  | succ N ih =>
    have hnext : ∀ j : ℕ, U - V (j + 1) ≤ r ^ j * (r * A) := by
      intro j
      rw [← mul_assoc, ← pow_succ]
      apply hdef
    have htail := ih (fun j => V (j + 1)) (r * A) (mul_nonneg hr'.le hA) hnext hz
    have hfirst := hdef 1
    simp only [pow_one] at hfirst
    have hscale : r * A + r / (2 - r) * (r * A) = 2 * (r / (2 - r) * A) := by
      field_simp
      ring
    have hsum :
        (∑ d ∈ range N, V (d + 1 + 1) / 2 ^ (d + 1 + 1)) =
          (∑ d ∈ range N, V (d + 1 + 1) / 2 ^ (d + 1)) / 2 := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun d _ => ?_
      rw [← div_mul_eq_div_div, pow_succ _ (d + 1)]
    rw [sum_range_succ', hsum]
    simp only [Nat.zero_add, pow_one]
    linarith only [htail, hfirst, hscale]

/-- A positive profile at scale zero which eventually vanishes cannot obey
a dyadic averaging inequality whose deficit multiplier `c` strictly exceeds
the transform of its coefficients at a rate `1 < r < 2`. -/
theorem dyadicDeficit_contraction (F : ℕ → ℝ) (U : ℝ) (hU : 0 < U) (hF0 : F 0 = U)
    (hvan : ∃ N, ∀ k ≥ N, F k = 0)
    (a b c r : ℝ) (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 < r) (hr2 : r < 2) (hgap : a / r ^ m + b * (r / (2 - r)) < c)
    (hstep : ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      a * F (k - m) + b * (∑ d ∈ range N, F (k + (d + 1)) / 2 ^ (d + 1)) ≤
        (a + b) * U - c * (U - F k)) : False := by
  have hr' : 0 < r := by linarith
  obtain ⟨N, hN⟩ := hvan
  have mem : N ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_self N)
  obtain ⟨k, -, hmax⟩ := exists_max_image (range (N + 1))
    (fun j => (U - F j) / r ^ j) ⟨N, mem⟩
  have htop : 0 < (U - F k) / r ^ k := by
    refine lt_of_lt_of_le ?_ (hmax N mem)
    rw [hN N le_rfl, sub_zero]
    positivity
  have hpos : 0 < U - F k := by
    simpa only [zero_mul] using (lt_div_iff₀ (pow_pos hr' k)).mp htop
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, hF0, sub_self] at hpos
    exact (lt_irrefl _) hpos
  have hdom (j : ℕ) : (U - F j) / r ^ j ≤ (U - F k) / r ^ k := by
    by_cases hj : j ≤ N
    · exact hmax j (mem_range.mpr (by omega))
    refine LE.le.trans ?_ (hmax N mem)
    rw [hN j (by omega), hN N le_rfl, sub_zero]
    exact div_le_div_of_nonneg_left hU.le (pow_pos hr' N) (pow_le_pow_right₀ hr.le (by omega))
  have hback : U - F (k - m) ≤ (U - F k) / r ^ m := by
    by_cases hmk : m ≤ k
    · have h := hdom (k - m)
      rw [div_le_div_iff₀ (pow_pos hr' _) (pow_pos hr' _)] at h
      apply (le_div_iff₀ (pow_pos hr' _)).mpr
      apply le_of_mul_le_mul_right _ (pow_pos hr' (k - m))
      rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]
    · rw [Nat.sub_eq_zero_of_le (by omega), hF0, sub_self]
      positivity
  have hfwd : ∀ j : ℕ, U - F (k + j) ≤ r ^ j * (U - F k) := by
    intro j
    have h := hdom (k + j)
    rw [div_le_div_iff₀ (pow_pos hr' _) (pow_pos hr' _), pow_add] at h
    apply le_of_mul_le_mul_right _ (pow_pos hr' k)
    convert h using 1
    ring
  have htail := dyadic_deficit_tail r U hr hr2 N (fun j => F (k + j)) (U - F k)
    hpos.le hfwd (hN (k + N) (by omega))
  have hstrict := mul_lt_mul_of_pos_right hgap hpos
  have hprev := mul_le_mul_of_nonneg_left hback ha
  have hfuture := mul_le_mul_of_nonneg_left htail hb
  simp only [div_eq_mul_inv] at hprev hstrict hfuture
  have h := hstep k hk N
  simp only [div_eq_mul_inv] at h
  linarith only [hprev, hfuture, hstrict, h]

/-- The rounded-path recurrence with scales separated by eight forces
at least a `1/274` fraction of the unrestricted optimum to be retained. -/
theorem dyadicDeficitImpossible (F : ℕ → ℝ) (U : ℝ) (hU : 0 < U) (hF0 : F 0 = U)
    (hvan : ∃ N, ∀ k ≥ N, F k = 0)
    (hstep : ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      8 * F (k - 3) + 7 * (∑ d ∈ range N, F (k + (d + 1)) / 2 ^ (d + 1)) ≤
        15 * ((8 / 274) * U + (1 - 8 / 274) * F k)) : False := by
  apply dyadicDeficit_contraction F U hU hF0 hvan 8 7 (15 * (1 - 8 / 274)) (12 / 11) 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro k hk N
  refine (hstep k hk N).trans ?_
  exact le_of_eq (by ring)

end RankingsWithoutFrequencies.Foundations.Choice
