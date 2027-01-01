module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortRoundsStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideScale

@[expose] public section

/-! # Arithmetic of grouping comparison layers -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

theorem sortRoundSpan_pos (y : ℕ) : 0 < sortRoundSpan y :=
  le_max_left 1 _

/-- The span either costs one layer or fits the exponential width estimate. -/
theorem sortRoundSpan_budget {y : ℕ} (hy : 1 ≤ y) :
    sortRoundSpan y ≤ 1 ∨ 4 ^ sortRoundSpan y ≤ y := by
  unfold sortRoundSpan
  rcases le_total (Nat.log 4 y) 1 with h | h
  · exact Or.inl (max_le le_rfl h)
  · right
    rw [max_eq_right h]
    exact Nat.pow_log_le_self 4 (by omega)

/-- Even after rounding down to full layers, each block handles at least
one quarter of the logarithm of the width multiplier plus one. -/
theorem sortRoundSpan_log_le (y : ℕ) :
    Real.logb 2 (1 + (y : ℝ)) ≤ 4 * (sortRoundSpan y : ℝ) := by
  have h : 1 + y ≤ 2 ^ (4 * sortRoundSpan y) := by
    calc
      1 + y ≤ 4 ^ (Nat.log 4 y + 1) := by
        rw [add_comm 1]
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) y
      _ ≤ 4 ^ (2 * sortRoundSpan y) := by
        apply Nat.pow_le_pow_right (by decide : 0 < 4)
        unfold sortRoundSpan
        omega
      _ = 2 ^ (4 * sortRoundSpan y) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← mul_assoc]
        rfl
  have hu : 1 + (y : ℝ) ≤ (2 : ℝ) ^ (4 * sortRoundSpan y) := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hu
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  simpa using hl

/-- A logarithmic-depth network takes at most a constant times
`1 + log₂ n / log₂ (1 + y)` full or partial blocks. -/
theorem sortRoundBudget_le {n y d D : ℕ} (hn : 2 ≤ n) (hy : 1 ≤ y)
    (hd : d ≤ D * Nat.clog 2 n) :
    (↑(d ⌈/⌉ sortRoundSpan y) : ℝ) ≤
      (1 + 8 * (D : ℝ)) * (1 + Real.logb 2 n / Real.logb 2 (1 + (y : ℝ))) := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have ha : 1 ≤ Real.logb 2 n := by
    simpa only [Real.logb_self_eq_one htwo] using
      Real.logb_le_logb_of_le htwo (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hb : 0 < Real.logb 2 (1 + (y : ℝ)) :=
    Real.logb_pos htwo (lt_add_of_pos_right _ (by exact_mod_cast hy))
  have hh : 0 < (sortRoundSpan y : ℝ) := by exact_mod_cast sortRoundSpan_pos y
  have hc : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans ha)
    have e : ⌈Real.logb 2 n⌉₊ = Nat.clog 2 n := by
      simpa using Real.natCeil_logb_natCast 2 n
    rw [e] at h
    linarith only [ha, h]
  have hd' : (d : ℝ) ≤ D * (2 * Real.logb 2 n) :=
    le_trans (show (d : ℝ) ≤ (D : ℝ) * Nat.clog 2 n by exact_mod_cast hd)
      (mul_le_mul_of_nonneg_left hc (by positivity))
  have ratio : (d : ℝ) / sortRoundSpan y ≤
      8 * (D : ℝ) * (Real.logb 2 n / Real.logb 2 (1 + (y : ℝ))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hh hb]
    calc
      _ ≤ D * (2 * Real.logb 2 n) * (4 * (sortRoundSpan y : ℝ)) :=
        mul_le_mul hd' (sortRoundSpan_log_le y) hb.le (le_trans (by positivity) hd')
      _ = _ := by ring
  have nonneg := div_nonneg (zero_le_one.trans ha) hb.le
  have rounding := (rounded_ratio d (sortRoundSpan_pos y)).2
  linarith only [rounding, ratio, nonneg, Nat.cast_nonneg (α := ℝ) D]

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
