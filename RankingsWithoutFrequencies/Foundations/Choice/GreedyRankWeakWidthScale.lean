module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakQuadraticStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMost
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlaneScale

/-! # Explicit square-root widths for relative recovery -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- A size-`k` population has less than `√k/2` minimax loss at width
`⌈2√k⌉`. At every width at most `√(2k/5)` the minimax loss is at least
`k/10` once `k ≥ 160` on at least `k/2` names. -/
theorem greedyRankWeakWidthScaleEight {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakWidthScaleEight V := by
  intro k hk t n fits
  constructor
  · have ht : 2 * Real.sqrt k ≤ (t : ℝ) := Nat.le_ceil _
    have hpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have hlarge : 4*k ≤ t*t := by
      have h : 4*(k : ℝ) ≤ (t : ℝ)*t := by nlinarith
      exact_mod_cast h
    have htwo : 2 ≤ t := by
      by_contra! h
      nlinarith
    let d := if n ≤ t+1 then 0 else weakPatternRadius t k
    have hl : d*t < k := by
      have hh := weakPatternRadius_candidate (t := t) hk
      unfold WeakPatternLossCandidate at hh
      unfold d
      split
      · rw [zero_mul]
        exact hk
      · nlinarith only [hh.2, Nat.mul_le_mul_right (weakPatternRadius t k) hh.1]
    have hl' : (d : ℝ)*t < k := by exact_mod_cast hl
    have hd : (d : ℝ) < Real.sqrt k / 2 := by
      apply lt_of_mul_lt_mul_right _ hpos.le
      nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) d)]
    have bound := greedyRankWeakMostEight (V := V) t k d htwo hk hlarge
    have plan : fits t (8*k*((n*n) ⌈/⌉ t)) d := bound.2 le_rfl
    exact ⟨d, ⟨⟨_, plan⟩, fun j hj =>
      (greedyRankWeakMostEight (V := V) t k j htwo hk hlarge).1.mp hj⟩, hd, plan⟩
  · intro large room v q d hv solve
    have h := greedyRankWeakPlaneScale (V := V) k v q d large room
      (Nat.le_sqrt.mpr (by rw [mul_assoc] at hv; omega)) solve
    let r := Nat.sqrt (2*k/5)
    have hr : 8 ≤ r := Nat.le_sqrt.mpr (by omega)
    have he : r*r ≤ 2*k/5 := Nat.sqrt_le _
    have hco : 10*(r+1) ≤ k := by
      have := Nat.mul_le_mul_right r hr
      omega
    have hk' : k ≤ 5*(d+r+1) := h.2
    omega

/-- The square-root width guarantee also holds within 12k ceil(n²/t) queries. -/
theorem greedyRankWeakWidthScale {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakWidthScale V := by
  intro k hk t n fits
  obtain ⟨⟨d,least,small,plan⟩,low⟩ := greedyRankWeakWidthScaleEight (V := V) k hk
  exact ⟨⟨d,least,small,WeakJoin.relax plan (Nat.mul_le_mul_right _ (by omega))⟩,low⟩

end RankingsWithoutFrequencies.Foundations.Choice
