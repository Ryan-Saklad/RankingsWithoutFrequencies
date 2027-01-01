module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankEgyptianCut
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankEgyptianDeficit

@[expose] public section

/-! # A rounded flow certificate for simultaneous winner retention -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- A positive optimum cannot satisfy the cut bounds at every scale
if each rounded stage recovers at most six parts in 121 of the deficit. -/
theorem greedyRankRealImpossible {X : Type*} (c : X → ℕ) (F : ℝ → ℝ)
    (U : ℝ) (hU : 0 < U)
    (hbnd : ∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U)
    (hvan : ∀ y : ℝ, U < y → F y = 0)
    (hstage : ∀ h : ℝ, 0 < h → ∃ (T : Finset X) (a : X → ℕ) (R : ℕ),
      R = ∑ e ∈ T, a e ∧
      (∀ e, h / 6 ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e) ∧
      (∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ)) ∧
      h * (R : ℝ) ≤ (6 / 121) * U + (1 - 6 / 121) * F h) : False := by
  apply greedyRankEgyptianDeficit F U hU hbnd hvan
  intro h hh N
  obtain ⟨T, a, R, hR, ha, hcut, hr⟩ := hstage h hh
  exact (greedyRankEgyptianCut c F h hh T a R hR ha hcut N).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))

end RankingsWithoutFrequencies.Foundations.Choice
