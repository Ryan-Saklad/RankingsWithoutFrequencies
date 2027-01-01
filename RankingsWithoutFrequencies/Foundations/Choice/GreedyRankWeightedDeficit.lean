module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankEgyptianDeficit
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedNumerics
import Mathlib.Tactic

@[expose] public section

/-! # Weighted cutoff contraction for rounded ranking flows -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- A positive optimum with linearly vanishing rounding error at small scales
and zero rounded flow at large scales cannot satisfy all of the averaged
stage bounds. The extra term is the maximum weighted cost of retaining only
part of the low paths. -/
theorem greedyRankWeightedDeficit (F : ℝ → ℝ) (U : ℝ) (hU : 0 < U)
    (hbnd : ∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U)
    (hvan : ∀ y : ℝ, U < y → F y = 0)
    (hstep : ∀ M : ℝ, 0 < M → ∀ h : ℝ, 0 < h →
      U - F h ≤ M * h ^ (3 / 13 : ℝ) →
      (∀ w : ℝ, 0 < w → U - F (w*h) ≤ M * h ^ (3 / 13 : ℝ) * w ^ (3 / 13 : ℝ)) →
      ∀ N : ℕ, 8 * F (h / 8) + 7 * (F (2*h)/2 + F (3*h)/3 + F (7*h)/7 + F (43*h)/43 +
        F (1807*h)/1807 + ∑ d ∈ range N, F (3263442 * 2 ^ (d+1) * h) / (3263442 * 2 ^ (d+1))) ≤
        15 * (F h + (8 / 108) * (1 - 13722 / 100000) * (M * h ^ (3 / 13 : ℝ)))) : False := by
  refine greedyRankReciprocalDeficit (3 / 13) 8 ((8 / 108) * (1 - 13722 / 100000))
    (by norm_num) (by norm_num) (by norm_num) greedyRankWeightedRatio ?_ F U hU hbnd hvan ?_
  · rw [show (8 : ℝ) - 1 = 7 by norm_num, show (2:ℝ)*8 - 1 = 15 by norm_num]
    exact greedyRankWeightedCoefficient.trans (by norm_num)
  intro M hM h hh hself hs N
  rw [show (8 : ℝ) - 1 = 7 by norm_num, show (2:ℝ)*8 - 1 = 15 by norm_num]
  exact hstep M hM h hh hself hs N

end RankingsWithoutFrequencies.Foundations.Choice
