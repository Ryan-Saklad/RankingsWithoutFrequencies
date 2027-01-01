module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedGain
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedEdge
import Mathlib.Tactic

@[expose] public section

/-! # Averaging partial extractions of a rounded path packing

The width of a low path determines the probability of extracting it.
Reversing the two finite sums shows that every such path contributes at
least one eighth of the rounding scale in expectation. The cost of the
remaining rounded flows can be bounded from a single envelope for the
deficit at all positive scales.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- A path of relative width `b` contributes its width times the probability
that the random cutoff reaches it. -/
private theorem weightedWidths {ι : Type*} (L : Finset ι) (z : ι → ℝ)
    (K : Finset ℕ) (p u : ℕ → ℝ)
    (hz : ∀ i ∈ L, 1 / 8 ≤ z i ∧ z i ≤ 1)
    (htail : ∀ b : ℝ, 1 / 8 ≤ b → b ≤ 1 → 1 / 8 ≤ b * (∑ k ∈ K with b ≤ u k, p k)) :
    (L.card : ℝ) * (1 / 8) ≤ ∑ k ∈ K, p k * (∑ i ∈ L with z i ≤ u k, z i) := by
  calc
    (L.card : ℝ) * (1 / 8) = ∑ _i ∈ L, (1 / 8 : ℝ) := by simp
    _ ≤ ∑ i ∈ L, z i * (∑ k ∈ K with z i ≤ u k, p k) :=
      sum_le_sum fun i hi => htail (z i) (hz i hi).1 (hz i hi).2
    _ = _ := by
      simp only [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [mul_comm]

/-- At a single cutoff, the saving is the average fractional reduction
in the common deficit envelope. -/
theorem weightedWidthSaving (rate : ℝ) (J : Finset ℕ) (w s : ℕ → ℝ)
    (F : ℝ → ℝ) (U h W Y P : ℝ) (hself : U - F h ≤ Y)
    (hs : ∀ y : ℝ, 0 < y → U - F (y * h) ≤ Y * y ^ (3 / 13 : ℝ))
    (hW : W ≤ F h) (hw : ∀ j ∈ J, 0 ≤ w j ∧ 0 < s j)
    (hmass : (∑ j ∈ J, w j) ≤ 1)
    (hstep : rate * P + ((1 - ∑ j ∈ J, w j) * W + ∑ j ∈ J, w j * F (s j * h)) ≤ U) :
    rate * P ≤ F h - W + Y - Y * (∑ j ∈ J, w j * (1 - s j ^ (3 / 13 : ℝ))) := by
  have hdef :
      ∑ j ∈ J, (w j * (U - Y) + Y * (w j * (1 - s j ^ (3 / 13 : ℝ)))) ≤
        ∑ j ∈ J, w j * F (s j * h) := by
    refine sum_le_sum fun j hj => ?_
    linarith only [mul_le_mul_of_nonneg_left (hs (s j) (hw j hj).2) (hw j hj).1]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum] at hdef
  have hrem := mul_le_mul_of_nonneg_left hself (sub_nonneg.mpr hmass)
  have hslack := mul_le_mul_of_nonneg_left hW (sum_nonneg fun j hj => (hw j hj).1)
  linarith only [hstep, hdef, hrem, hslack]

/-- A distribution on cutoffs with inverse-width tail gives a bound on
the number of paths at a fixed scale in terms of its mean saving `B`. -/
theorem weightedRankAverageAt {ι : Type*} (rate : ℝ) (hrate : 8 ≤ rate)
    (L : Finset ι) (z : ι → ℝ) (R : ℕ) (F : ℝ → ℝ) (U h Y W B : ℝ)
    (K J : Finset ℕ) (p u : ℕ → ℝ) (w s : ℕ → ℕ → ℝ)
    (hh : 0 < h) (hY : 0 ≤ Y) (hself : U - F h ≤ Y)
    (hs : ∀ y : ℝ, 0 < y → U - F (y * h) ≤ Y * y ^ (3 / 13 : ℝ))
    (hW : W ≤ F h) (hWeq : W + h * L.card = h * R)
    (hz : ∀ i ∈ L, 1 / 8 ≤ z i ∧ z i ≤ 1)
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : (∑ k ∈ K, p k) = 1)
    (htail : ∀ b : ℝ, 1 / 8 ≤ b → b ≤ 1 → 1 / 8 ≤ b * (∑ k ∈ K with b ≤ u k, p k))
    (hw : ∀ k ∈ K, ∀ j ∈ J, 0 ≤ w k j ∧ 0 < s k j)
    (hmass : ∀ k ∈ K, (∑ j ∈ J, w k j) ≤ 1)
    (hgain : B ≤ ∑ k ∈ K, p k * (∑ j ∈ J, w k j * (1 - s k j ^ (3 / 13 : ℝ))))
    (hstep : ∀ k ∈ K, rate * (h * ∑ i ∈ L with z i ≤ u k, z i) +
      ((1 - ∑ j ∈ J, w k j) * W + ∑ j ∈ J, w k j * F (s k j * h)) ≤ U) :
    h * (R : ℝ) ≤ F h + (8 / rate) * (1 - B) * Y := by
  have hr : 0 < rate := by linarith only [hrate]
  have hcost :
      ∑ k ∈ K, (rate * h) * (p k * (∑ i ∈ L with z i ≤ u k, z i)) ≤
        ∑ k ∈ K, (p k * (F h - W + Y) -
          Y * (p k * (∑ j ∈ J, w k j * (1 - s k j ^ (3 / 13 : ℝ))))) := by
    refine sum_le_sum fun k hk => ?_
    have h := weightedWidthSaving rate J (w k) (s k) F U h W Y _ hself hs hW
      (hw k hk) (hmass k hk) (hstep k hk)
    linarith only [mul_le_mul_of_nonneg_left h (hp k hk)]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, hprob, one_mul, ← mul_sum] at hcost
  have hl := mul_le_mul_of_nonneg_left (weightedWidths L z K p u hz htail)
    (show (0 : ℝ) ≤ rate * h by positivity)
  have hu := mul_le_mul_of_nonneg_left hgain hY
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith only [hl, hu, hcost, congrArg (rate * ·) hWeq,
    mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hW)]

/-- A distribution on cutoffs with inverse-width tail gives a bound on
the number of paths at a fixed scale in terms of its mean saving `B`. -/
theorem weightedRankAverageCore {ι : Type*}
    (L : Finset ι) (z : ι → ℝ) (R : ℕ) (F : ℝ → ℝ) (U h Y W B : ℝ)
    (K J : Finset ℕ) (p u : ℕ → ℝ) (w s : ℕ → ℕ → ℝ)
    (hh : 0 < h) (hY : 0 ≤ Y) (hself : U - F h ≤ Y)
    (hs : ∀ y : ℝ, 0 < y → U - F (y * h) ≤ Y * y ^ (3 / 13 : ℝ))
    (hW : W ≤ F h) (hWeq : W + h * L.card = h * R)
    (hz : ∀ i ∈ L, 1 / 8 ≤ z i ∧ z i ≤ 1)
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : (∑ k ∈ K, p k) = 1)
    (htail : ∀ b : ℝ, 1 / 8 ≤ b → b ≤ 1 → 1 / 8 ≤ b * (∑ k ∈ K with b ≤ u k, p k))
    (hw : ∀ k ∈ K, ∀ j ∈ J, 0 ≤ w k j ∧ 0 < s k j)
    (hmass : ∀ k ∈ K, (∑ j ∈ J, w k j) ≤ 1)
    (hgain : B ≤ ∑ k ∈ K, p k * (∑ j ∈ J, w k j * (1 - s k j ^ (3 / 13 : ℝ))))
    (hstep : ∀ k ∈ K, 108 * (h * ∑ i ∈ L with z i ≤ u k, z i) +
      ((1 - ∑ j ∈ J, w k j) * W + ∑ j ∈ J, w k j * F (s k j * h)) ≤ U) :
    h * (R : ℝ) ≤ F h + (8 / 108) * (1 - B) * Y :=
  weightedRankAverageAt 108 (by norm_num) L z R F U h Y W B K J p u w s hh hY
    hself hs hW hWeq hz hp hprob htail hw hmass hgain hstep

/-- Averaging the partial-path certificate over 128 width cutoffs and
128 residual scales saves at least 0.13722 of the deficit envelope. -/
theorem weightedRankAverage {ι : Type*}
    (L : Finset ι) (z : ι → ℝ) (R : ℕ) (F : ℝ → ℝ) (U h M W : ℝ)
    (hh : 0 < h) (hM : 0 < M) (hself : U - F h ≤ M * h ^ (3 / 13 : ℝ))
    (hs : ∀ w : ℝ, 0 < w → U - F (w * h) ≤ M * h ^ (3 / 13 : ℝ) * w ^ (3 / 13 : ℝ))
    (hW : W ≤ F h) (hWeq : W + h * L.card = h * R)
    (hz : ∀ i ∈ L, 1 / 8 ≤ z i ∧ z i ≤ 1)
    (hstep : ∀ (u : ℝ) (J : Finset ℕ) (w s : ℕ → ℝ), 1 / 8 ≤ u → u ≤ 1 →
      (∀ j ∈ J, 0 ≤ w j ∧ u < s j) → (∑ j ∈ J, w j) ≤ 1 - u →
      (∀ t : ℝ, u ≤ t → t < 1 →
        (∑ j ∈ J, w j * (s j * (⌊t / s j⌋₊ : ℝ))) ≤ t - u) →
      108 * (h * ∑ i ∈ L with z i ≤ u, z i) +
        ((1 - ∑ j ∈ J, w j) * W + ∑ j ∈ J, w j * F (s j * h)) ≤ U) :
    h * (R : ℝ) ≤ F h + (8 / 108) * (1 - 13722 / 100000) * (M * h ^ (3 / 13 : ℝ)) := by
  have hu {k : ℕ} (hk : k ∈ range 128) : 0 < weightedU k :=
    lt_of_lt_of_le (by norm_num) (weightedU_bounds hk).1
  have hv {k : ℕ} (hk : k ∈ range 128) (j : ℕ) : weightedU k < weightedU k * weightedV j :=
    lt_mul_of_one_lt_right (hu hk) (weightedV_gt_one j)
  refine weightedRankAverageCore L z R F U h (M * h ^ (3 / 13 : ℝ)) W
    (13722 / 100000) (range 128) (range 128)
    weightedPi weightedU weightedW (fun k j => weightedU k * weightedV j)
    hh (by positivity) hself hs hW hWeq hz (fun k _ => weightedPi_nonneg k)
    weightedPi_sum weightedPi_tail ?_ ?_ greedyRankWeightedGain ?_
  · exact fun _ hk j hj => ⟨(weightedW_bounds hk hj).1, (hu hk).trans (hv hk j)⟩
  · exact fun _ hk => (weightedW_mass hk).trans (sub_le_self _ (hu hk).le)
  · intro k hk
    exact hstep (weightedU k) (range 128) (weightedW k) (fun j => weightedU k * weightedV j)
      (weightedU_bounds hk).1 (weightedU_bounds hk).2
      (fun j hj => ⟨(weightedW_bounds hk hj).1, hv hk j⟩) (weightedW_mass hk)
      (fun t hut ht => greedyRankWeightedEdge (weightedU k) t (weightedW k)
        (weightedU_bounds hk).1 hut ht (fun _ hj => weightedW_bounds hk hj))

end RankingsWithoutFrequencies.Foundations.Choice
