module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-! # Reserving edge capacity for a weighted mixture of rounded flows

Count integer rectangles under the hyperbola by their height. On the
uniform grid the seven nonempty rows suffice for all loads below one
at every cutoff u ≥ 1/8. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

private theorem credit_edge_rows (m y n : ℕ) (hy : y < 8 * m) :
    ∑ j ∈ range n, y / (m + 1 + j) =
      ∑ i ∈ range 7, min n (y / (i + 1) - m) := by
  have hcol (j : ℕ) :
      y / (m + 1 + j) =
        ∑ i ∈ range 7, if (i + 1) * (m + 1 + j) ≤ y then 1 else 0 := by
    have hb : y / (m + 1 + j) < 8 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    have he : (range 7).filter (fun i => (i + 1) * (m + 1 + j) ≤ y) =
        range (y / (m + 1 + j)) := by
      ext i
      rw [mem_filter, mem_range, mem_range, ← Nat.le_div_iff_mul_le (by omega)]
      omega
    rw [sum_boole, he, card_range, Nat.cast_id]
  simp_rw [hcol]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : (range n).filter (fun j => (i + 1) * (m + 1 + j) ≤ y) =
      range (min n (y / (i + 1) - m)) := by
    ext j
    rw [mem_filter, mem_range, mem_range, mul_comm, ← Nat.le_div_iff_mul_le (by omega)]
    omega
  rw [sum_boole, he, card_range, Nat.cast_id]

private theorem credit_edge_zero (m y k : ℕ) (hk : 0 < k) (h : y < k * m) :
    min (2 * m) (y / k - m) + min m (y / k - m) = 0 := by
  have : y / k < m := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact h)
  omega

private theorem credit_edge_linear (m y k : ℕ) (hk : 0 < k) (h : k * m ≤ y) :
    k * (min (2 * m) (y / k - m) + min m (y / k - m)) + 2 * (k * m) ≤ 2 * y := by
  have h₁ : m ≤ y / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact h)
  have h₂ : k * (min (2 * m) (y / k - m) + min m (y / k - m) + 2 * m) ≤
      k * (2 * (y / k)) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, show k * (2 * m) = 2 * (k * m) by ring,
    show k * (2 * (y / k)) = 2 * (k * (y / k)) by ring] at h₂
  exact h₂.trans (Nat.mul_le_mul_left 2 (Nat.mul_div_le y k))

private theorem credit_edge_middle (m y k : ℕ) (hk : 0 < k) (h : k * m ≤ y) :
    k * (min (2 * m) (y / k - m) + min m (y / k - m)) ≤ y := by
  have : m ≤ y / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact h)
  exact le_trans (Nat.mul_le_mul_left _ (by omega : min (2 * m) (y / k - m) +
    min m (y / k - m) ≤ y / k)) (Nat.mul_div_le y k)

private theorem credit_edge_capped (m y k : ℕ) :
    min (2 * m) (y / k - m) + min m (y / k - m) ≤ 3 * m := by omega

-- On each interval between consecutive multiples of m, use an affine upper
-- bound for each row, stopping each of its two parts at its cap.
set_option maxHeartbeats 1600000 in
private theorem credit_edge_total (m y : ℕ) (hlo : m ≤ y) (hy : y < 8 * m) :
    (∑ j ∈ range (2 * m), y / (m + 1 + j)) + (∑ j ∈ range m, y / (m + 1 + j)) ≤
      2 * (y - m) := by
  rw [credit_edge_rows m y (2 * m) hy, credit_edge_rows m y m hy, ← sum_add_distrib]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [Nat.mul_sub]
  refine Nat.le_sub_of_add_le ?_
  by_cases u1 : y < 2 * m
  · linarith only [hlo, hy, u1,
      credit_edge_linear m y 1 (by decide) (by omega),
      credit_edge_zero m y 2 (by decide) (by omega),
      credit_edge_zero m y 3 (by decide) (by omega),
      credit_edge_zero m y 4 (by decide) (by omega),
      credit_edge_zero m y 5 (by decide) (by omega),
      credit_edge_zero m y 6 (by decide) (by omega),
      credit_edge_zero m y 7 (by decide) (by omega)]
  by_cases u2 : y < 3 * m
  · linarith only [hlo, hy, u1, u2,
      credit_edge_middle m y 1 (by decide) (by omega),
      credit_edge_linear m y 2 (by decide) (by omega),
      credit_edge_zero m y 3 (by decide) (by omega),
      credit_edge_zero m y 4 (by decide) (by omega),
      credit_edge_zero m y 5 (by decide) (by omega),
      credit_edge_zero m y 6 (by decide) (by omega),
      credit_edge_zero m y 7 (by decide) (by omega)]
  by_cases u3 : y < 4 * m
  · linarith only [hlo, hy, u1, u2, u3,
      credit_edge_capped m y 1,
      credit_edge_linear m y 2 (by decide) (by omega),
      credit_edge_linear m y 3 (by decide) (by omega),
      credit_edge_zero m y 4 (by decide) (by omega),
      credit_edge_zero m y 5 (by decide) (by omega),
      credit_edge_zero m y 6 (by decide) (by omega),
      credit_edge_zero m y 7 (by decide) (by omega)]
  by_cases u4 : y < 5 * m
  · linarith only [hlo, hy, u1, u2, u3, u4,
      credit_edge_capped m y 1,
      credit_edge_middle m y 2 (by decide) (by omega),
      credit_edge_linear m y 3 (by decide) (by omega),
      credit_edge_linear m y 4 (by decide) (by omega),
      credit_edge_zero m y 5 (by decide) (by omega),
      credit_edge_zero m y 6 (by decide) (by omega),
      credit_edge_zero m y 7 (by decide) (by omega)]
  by_cases u5 : y < 6 * m
  · linarith only [hlo, hy, u1, u2, u3, u4, u5,
      credit_edge_capped m y 1,
      credit_edge_middle m y 2 (by decide) (by omega),
      credit_edge_linear m y 3 (by decide) (by omega),
      credit_edge_linear m y 4 (by decide) (by omega),
      credit_edge_linear m y 5 (by decide) (by omega),
      credit_edge_zero m y 6 (by decide) (by omega),
      credit_edge_zero m y 7 (by decide) (by omega)]
  by_cases u6 : y < 7 * m
  · linarith only [hlo, hy, u1, u2, u3, u4, u5, u6,
      credit_edge_capped m y 1,
      credit_edge_capped m y 2,
      credit_edge_middle m y 3 (by decide) (by omega),
      credit_edge_linear m y 4 (by decide) (by omega),
      credit_edge_linear m y 5 (by decide) (by omega),
      credit_edge_linear m y 6 (by decide) (by omega),
      credit_edge_zero m y 7 (by decide) (by omega)]
  linarith only [hlo, hy, u1, u2, u3, u4, u5, u6,
      credit_edge_capped m y 1,
      credit_edge_capped m y 2,
      credit_edge_middle m y 3 (by decide) (by omega),
      credit_edge_linear m y 4 (by decide) (by omega),
      credit_edge_linear m y 5 (by decide) (by omega),
      credit_edge_linear m y 6 (by decide) (by omega),
      credit_edge_linear m y 7 (by decide) (by omega)]

private theorem credit_edge_charges (m y : ℕ) (hlo : m ≤ y) (hhi : y < 8 * m) :
    (∑ j ∈ range (2 * m), (((y / (m + 1 + j) : ℕ) : ℝ) +
      if j < m then ((y / (m + 1 + j) : ℕ) : ℝ) else 0)) ≤ 2 * ((y : ℝ) - m) := by
  have he : (range (2 * m)).filter (fun j => j < m) = range m := by
    ext j
    rw [mem_filter, mem_range, mem_range]
    omega
  rw [sum_add_distrib, ← sum_filter, he]
  have h := Nat.cast_le (α := ℝ) |>.mpr (credit_edge_total m y hlo hhi)
  simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlo, Nat.cast_ofNat] using h

/-- At a cutoff u of at least one eighth, the 2m rounded scales with the
two indicated weight caps leave room to remove u on every edge of load
between u and one, measured relative to the base scale. -/
theorem greedyRankCreditEdge (m : ℕ) (hm : 0 < m) (u t : ℝ) (w : ℕ → ℝ)
    (hu : 1 / 8 ≤ u) (hut : u ≤ t) (ht : t < 1)
    (hw : ∀ j ∈ range (2 * m), 0 ≤ w j ∧ w j ≤
      if j < m then 1 / ((m : ℝ) + 1 + (j : ℝ)) else 1 / (2 * ((m : ℝ) + 1 + (j : ℝ)))) :
    ∑ j ∈ range (2 * m), w j * ((u * (1 + ((j : ℝ) + 1) / m)) *
      (⌊t / (u * (1 + ((j : ℝ) + 1) / m))⌋₊ : ℝ)) ≤ t - u := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < (m : ℝ) := by positivity
  let y := ⌊(m : ℝ) * t / u⌋₊
  have hlo : m ≤ y := by
    apply Nat.le_floor
    rw [le_div_iff₀ hu0]
    exact mul_le_mul_of_nonneg_left hut hm0.le
  have hhi : y < 8 * m := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    rw [div_lt_iff₀ hu0]
    nlinarith [mul_lt_mul_of_pos_left ht hm0, mul_le_mul_of_nonneg_left hu hm0.le]
  have hf (j : ℕ) :
      ⌊t / (u * (1 + ((j : ℝ) + 1) / m))⌋₊ = y / (m + 1 + j) := by
    unfold y
    rw [← Nat.floor_div_natCast]
    push_cast
    congr 1
    field_simp
    ring
  simp_rw [hf]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (credit_edge_charges m y hlo hhi)
    (by positivity : 0 ≤ u / (2 * m))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hbound := (hw j hj).2
    have hp : 0 < (m : ℝ) + 1 + (j : ℝ) := by positivity
    by_cases hj' : j < m
    · rw [ite_eq_left hj'] at hbound ⊢
      refine (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq ?_
      field_simp
      ring
    · rw [ite_eq_right hj'] at hbound ⊢
      refine (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq ?_
      field_simp
      ring
  · have hle : (y : ℝ) * u ≤ (m : ℝ) * t :=
      (le_div_iff₀ hu0).mp (Nat.floor_le (by positivity))
    field_simp
    linarith

/-- The 4096-step grid leaves room for the cutoff removal. -/
theorem greedyRankCreditEdge4096 (u t : ℝ) (w : ℕ → ℝ)
    (hu : 1 / 8 ≤ u) (hut : u ≤ t) (ht : t < 1)
    (hw : ∀ j ∈ range 8192, 0 ≤ w j ∧ w j ≤
      if j < 4096 then 1 / (4097 + (j : ℝ)) else 1 / (2 * (4097 + (j : ℝ)))) :
    ∑ j ∈ range 8192, w j * ((u * (1 + ((j : ℝ) + 1) / 4096)) *
      (⌊t / (u * (1 + ((j : ℝ) + 1) / 4096))⌋₊ : ℝ)) ≤ t - u := by
  have h := greedyRankCreditEdge 4096 (by decide) u t w hu hut ht
  norm_num at h hw ⊢
  exact h hw

end RankingsWithoutFrequencies.Foundations.Choice
