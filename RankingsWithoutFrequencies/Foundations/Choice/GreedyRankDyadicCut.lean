module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

/-! # Dyadic cut bound for rounded flows

At a scale `h` the stage uses one unit on edges of capacity in `[h / 8, h)`,
then integer multiples of `h` on larger edges. On a tight stage cut, comparing
the same edges at smaller and larger scales bounds a weighted sum of rounded
flow values. The argument applies to any finite cut, including the cuts of
the allowed rank-prefix graph. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- Halving a nonnegative real repeatedly loses at least one unit in the sum
of its rounded halves whenever the starting integer part is positive. -/
theorem dyadicFloorTail (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (∑ d ∈ range N, ⌊t / 2 ^ (d + 1)⌋₊) ≤ ⌊t⌋₊ - 1 := by
  induction N generalizing t with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    have hs : (∑ d ∈ range N, ⌊t / 2 ^ (d + 1 + 1)⌋₊) =
        ∑ d ∈ range N, ⌊t / 2 / 2 ^ (d + 1)⌋₊ := by
      refine sum_congr rfl fun d _ => ?_
      rw [div_div, pow_succ _ (d + 1), mul_comm (2 : ℝ)]
    rw [hs, show (0 + 1 : ℕ) = 1 from rfl, pow_one]
    have ht' : 0 ≤ t / 2 := by positivity
    have hmul : 2 * ⌊t / 2⌋₊ ≤ ⌊t⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith [Nat.floor_le ht']
    specialize ih (t / 2) ht'
    omega

/-- One edge of the stage cut pays for its rounded fine-scale capacity and
seven copies of every successively halved capacity. -/
theorem greedyRankDyadicEdge (c a : ℕ) (h : ℝ) (hh : 0 < h) (N : ℕ)
    (ha : h / 8 ≤ (c : ℝ) → max 1 ⌊(c : ℝ) / h⌋₊ ≤ a) :
    ⌊(c : ℝ) / (h / 8)⌋₊ + 7 * (∑ d ∈ range N, ⌊(c : ℝ) / (h * 2 ^ (d + 1))⌋₊)
      ≤ 15 * a := by
  have htail := dyadicFloorTail ((c : ℝ) / h) (by positivity) N
  simp_rw [div_div] at htail
  by_cases hc : h / 8 ≤ (c : ℝ)
  · have hfine : ⌊(c : ℝ) / (h / 8)⌋₊ < 8 * (⌊(c : ℝ) / h⌋₊ + 1) := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      push_cast
      refine lt_of_le_of_lt (Nat.floor_le (by positivity)) ?_
      rw [show (c : ℝ) / (h / 8) = 8 * ((c : ℝ) / h) by ring]
      exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (by norm_num)
    specialize ha hc
    omega
  · have h0 : ⌊(c : ℝ) / (h / 8)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (lt_of_not_ge hc))
    have h1 : ⌊(c : ℝ) / h⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hh).mpr (by linarith))
    omega

/-- Across any tight stage cut, the weighted sum of rounded flow values at
scales `h / 8` and `2h, 4h, …, 2^N h` is bounded by fifteen times the stage
value. The only required information about the flows is their cut bounds. -/
theorem greedyRankDyadicCut {E : Type*} (T : Finset E) (c a : E → ℕ) (R : ℕ)
    (h : ℝ) (hh : 0 < h) (N : ℕ) (F : ℝ → ℝ)
    (hR : R = ∑ e ∈ T, a e)
    (ha : ∀ e, h / 8 ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e)
    (hF : ∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ)) :
    8 * F (h / 8) + 7 * (∑ d ∈ range N, (1 / (2 : ℝ) ^ (d + 1)) * F (h * 2 ^ (d + 1))) ≤
      15 * h * (R : ℝ) := by
  let b (y : ℝ) (e : E) := ⌊(c e : ℝ) / y⌋₊
  have hsum : (∑ e ∈ T, b (h / 8) e) +
      7 * (∑ d ∈ range N, ∑ e ∈ T, b (h * 2 ^ (d + 1)) e) ≤ 15 * R := by
    rw [hR, sum_comm (s := range N), mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun e _ => greedyRankDyadicEdge (c e) (a e) h hh N (ha e)
  have hfine : 8 * F (h / 8) ≤ h * ((∑ e ∈ T, b (h / 8) e : ℕ) : ℝ) := by
    have hj := hF (h / 8) (by positivity)
    dsimp [b]
    linarith
  have hcoarse :
      (∑ d ∈ range N, (1 / (2 : ℝ) ^ (d + 1)) * F (h * 2 ^ (d + 1))) ≤
      h * ((∑ d ∈ range N, ∑ e ∈ T, b (h * 2 ^ (d + 1)) e : ℕ) : ℝ) := by
    rw [Nat.cast_sum, mul_sum]
    refine sum_le_sum fun d _ => ?_
    apply le_trans (mul_le_mul_of_nonneg_left (hF (h * 2 ^ (d + 1)) (by positivity))
      (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (d + 1)))
    dsimp [b]
    exact le_of_eq (by field_simp)
  have hj := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hsum) hh.le
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hj
  norm_num only [Nat.cast_ofNat] at hj
  linarith

end RankingsWithoutFrequencies.Foundations.Choice
