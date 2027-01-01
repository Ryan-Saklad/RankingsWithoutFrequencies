module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedData
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedGrid
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedNumerics
import Mathlib.Tactic

@[expose] public section

/-! # Certified saving from the weighted cutoff grid

The path extraction threshold and the residual scale have separate upper bounds
on their three-thirteenths powers. Multiplying those bounds before averaging
gives a lower bound on the gain, even at scales above one.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeightedGrid

/-- Weight of residual scale number `j` for cutoff number `k`. -/
noncomputable def weightedW (k j : ℕ) : ℝ := (W k j : ℝ) / P

private theorem grid_precision_pos : 0 < P := by decide

private theorem grid_den_pos {k : ℕ} (hk : k ∈ range 128) : 0 < D k := by
  rw [mem_range] at hk
  unfold D
  omega

/-- Each weight satisfies the cap for its scale interval. -/
theorem weightedW_bounds {k j : ℕ} (hk : k ∈ range 128) (hj : j ∈ range 128) :
    0 ≤ weightedW k j ∧ weightedW k j ≤
      if j < 64 then 1 / (65 + (j : ℝ)) else 1 / (2 * (65 + (j : ℝ))) := by
  have h := w_bound k j (mem_range.mp hk) (mem_range.mp hj)
  have hp : 0 < (P : ℝ) := by exact_mod_cast grid_precision_pos
  unfold weightedW
  refine ⟨by positivity, ?_⟩
  split_ifs at h ⊢ <;> rw [div_le_div_iff₀ hp (by positivity), one_mul] <;>
    exact_mod_cast h

/-- The residual mixture uses at most the mass left by the cutoff. -/
theorem weightedW_mass {k : ℕ} (hk : k ∈ range 128) :
    ∑ j ∈ range 128, weightedW k j ≤ 1 - weightedU k := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast grid_precision_pos
  have hd : 0 < (D k : ℝ) := by exact_mod_cast grid_den_pos hk
  have h : ((∑ j ∈ range 128, W k j : ℕ) : ℝ) * D k + 128 * P ≤ (P : ℝ) * D k := by
    exact_mod_cast mass_bound k (mem_range.mp hk)
  change (∑ j ∈ range 128, (W k j : ℝ) / P) ≤ 1 - 128 / (D k : ℝ)
  rw [← sum_div, ← Nat.cast_sum, div_le_iff₀ hp]
  field_simp
  linarith only [h]

private theorem scale_power_estimate {k j : ℕ} (hk : k ∈ range 128) (hj : j ∈ range 128) :
    (weightedU k * weightedV j) ^ (3 / 13 : ℝ) ≤
      ((U k : ℝ) / P) * ((V j : ℝ) / P) := by
  have hU : weightedU k ^ (3 / 13 : ℝ) ≤ (U k : ℝ) / P := by
    have h := greedyRankWeightedRpow_le (grid_den_pos hk) grid_precision_pos
      (u_bound k (mem_range.mp hk))
    simpa only [Nat.cast_ofNat, weightedU, D] using h
  have hV : weightedV j ^ (3 / 13 : ℝ) ≤ (V j : ℝ) / P := by
    have h := greedyRankWeightedRpow_le (by decide : 0 < (64 : ℕ)) grid_precision_pos
      (v_bound j (mem_range.mp hj))
    rw [show weightedV j = ((65 + j : ℕ) : ℝ) / (64 : ℕ) by
      unfold weightedV
      push_cast
      ring]
    exact h
  have hu : 0 ≤ weightedU k := by unfold weightedU; positivity
  have hv : 0 ≤ weightedV j := by unfold weightedV; positivity
  rw [Real.mul_rpow hu hv]
  exact mul_le_mul hU hV (Real.rpow_nonneg hv _) (by positivity)

private theorem weighted_saving_term {k j : ℕ} (hk : k ∈ range 128) (hj : j ∈ range 128) :
    ((πnum k : ℝ) * (W k j * (P : ℝ) ^ 2) -
      (πnum k : ℝ) * (W k j * ((U k : ℝ) * V j))) / (1024 * (P : ℝ) ^ 3) ≤
    weightedPi k * (weightedW k j * (1 - (weightedU k * weightedV j) ^ (3 / 13 : ℝ))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (scale_power_estimate hk hj) 1)
    (weightedW_bounds hk hj).1) (weightedPi_nonneg k))
  change _ ≤ (πnum k : ℝ) / 1024 * (((W k j : ℝ) / P) * _)
  apply le_of_eq
  have hp : 0 < (P : ℝ) := by exact_mod_cast grid_precision_pos
  field_simp

/-- Averaging the residual-flow savings over all cutoff and scale pairs
gives a gain of at least 0.13722. -/
theorem greedyRankWeightedGain :
    (13722 : ℝ) / 100000 ≤ ∑ k ∈ range 128, weightedPi k *
      (∑ j ∈ range 128, weightedW k j * (1 - (weightedU k * weightedV j) ^ (3 / 13 : ℝ))) := by
  let a := ∑ k ∈ range 128, πnum k * ∑ j ∈ range 128, W k j * P ^ 2
  let b := ∑ k ∈ range 128, πnum k * ∑ j ∈ range 128, W k j * (U k * V j)
  have hi : 13722 * 1024 * P ^ 3 + 100000 * b ≤ 100000 * a := gain_bound
  have hp : 0 < (P : ℝ) := by exact_mod_cast grid_precision_pos
  have hr : (13722 : ℝ) * 1024 * (P : ℝ) ^ 3 + 100000 * b ≤ 100000 * (a : ℝ) := by
    exact_mod_cast hi
  refine le_trans (b := ((a : ℝ) - b) / (1024 * (P : ℝ) ^ 3)) ?_ ?_
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hr]
  · dsimp only [a, b]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact sum_le_sum fun _ hk => sum_le_sum fun _ hj => weighted_saving_term hk hj

end RankingsWithoutFrequencies.Foundations.Choice
