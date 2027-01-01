module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

/-! # A cutoff distribution for retaining low paths

The grid is uniform in the reciprocal of a path width. Its upper tail
retains any width in the interval from one eighth to one with expected
contribution at least one eighth. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- The upper endpoint of cell `k` in the reciprocal grid, indexed from zero. -/
noncomputable def weightedU (k : ℕ) : ℝ := 128 / ((1024 - 7 * (k + 1) : ℕ) : ℝ)

/-- The mass of a cutoff. The last cell includes a point mass of one eighth. -/
noncomputable def weightedPi (k : ℕ) : ℝ := ((if k = 127 then 135 else 7 : ℕ) : ℝ) / 1024

/-- Scale multiplier for a finer rounded flow kept after the extraction. -/
noncomputable def weightedV (j : ℕ) : ℝ := 1 + ((j : ℝ) + 1) / 64

theorem weightedV_gt_one (j : ℕ) : 1 < weightedV j := by
  unfold weightedV
  exact lt_add_of_pos_right _ (by positivity)

theorem weightedU_bounds {k : ℕ} (hk : k ∈ range 128) :
    1 / 8 ≤ weightedU k ∧ weightedU k ≤ 1 := by
  have h := mem_range.mp hk
  have hlo : (128 : ℝ) ≤ ((1024 - 7 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 128 ≤ 1024 - 7 * (k + 1))
  have hhi : ((1024 - 7 * (k + 1) : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast Nat.sub_le 1024 (7 * (k + 1))
  have pos : (0 : ℝ) < ((1024 - 7 * (k + 1) : ℕ) : ℝ) := by linarith
  unfold weightedU
  constructor
  · exact (le_div_iff₀ pos).mpr (by linarith)
  · exact (div_le_iff₀ pos).mpr (by linarith)

theorem weightedPi_nonneg (k : ℕ) : 0 ≤ weightedPi k := by
  unfold weightedPi
  positivity

private theorem weightedPi_prefix (k : ℕ) (hk : k ≤ 127) :
    ∑ j ∈ range k, weightedPi j = (k : ℝ) * (7 / 1024) := by
  calc
    _ = ∑ _j ∈ range k, (7 / 1024 : ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      have h : j ≠ 127 := ne_of_lt (lt_of_lt_of_le (mem_range.mp hj) hk)
      simp [weightedPi, h]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem weightedPi_sum : ∑ k ∈ range 128, weightedPi k = 1 := by
  rw [sum_range_succ, weightedPi_prefix 127 le_rfl]
  norm_num [weightedPi]

/-- At any width in the band, the width times its probability of extraction
is at least the bottom of the band. In particular equality of the width and
the cutoff counts as an extraction. -/
theorem weightedPi_tail (b : ℝ) (hb : 1 / 8 ≤ b) (hb' : b ≤ 1) :
    1 / 8 ≤ b * (∑ k ∈ range 128 with b ≤ weightedU k, weightedPi k) := by
  let s := (range 128).filter (fun k => ¬ b ≤ weightedU k)
  have split : (∑ k ∈ range 128 with b ≤ weightedU k, weightedPi k) +
      ∑ k ∈ s, weightedPi k = 1 :=
    (sum_filter_add_sum_filter_not _ _ _).trans weightedPi_sum
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hk : k ∈ s := max'_mem s hs
    have hk₁ := mem_range.mp (mem_filter.mp hk).1
    have hkb := lt_of_not_ge (mem_filter.mp hk).2
    have hk₂ : k ≠ 127 := by
      intro he
      rw [he] at hkb
      norm_num [weightedU] at hkb
      linarith
    have hsub : s ⊆ range (k + 1) := fun j hj =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hj))
    have hmass := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => weightedPi_nonneg j)
    rw [weightedPi_prefix _ (by omega), Nat.cast_add, Nat.cast_one] at hmass
    have hd : 0 < ((1024 - 7 * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 1024 - 7 * (k + 1))
    have hprod := (div_lt_iff₀ hd).mp hkb
    rw [Nat.cast_sub (by omega : 7 * (k + 1) ≤ 1024)] at hprod
    push_cast at hprod
    have hb₀ : 0 ≤ b := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (show 1 - ((k : ℝ) + 1) * (7 / 1024) ≤
      (∑ j ∈ range 128 with b ≤ weightedU j, weightedPi j) by linarith) hb₀)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, add_zero] at split
    rw [split, mul_one]
    exact hb

end RankingsWithoutFrequencies.Foundations.Choice
