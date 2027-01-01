module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankEgyptianCut
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedDeficit
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedAverage

@[expose] public section

/-! # From partial path extraction to a uniform bound on the rounded deficit -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- A positive unrestricted optimum cannot satisfy the partial extraction
inequalities at every scale. Averaging the path widths bounds the stage
capacity, and comparing its cut at reciprocal scales forces a contraction. -/
theorem greedyRankWeightedImpossible {X : Type*}
    (c : X → ℕ) (F : ℝ → ℝ) (U : ℝ) (hU : 0 < U)
    (hbnd : ∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U)
    (hvan : ∀ y : ℝ, U < y → F y = 0)
    (hstage : ∀ h : ℝ, 0 < h → ∃ (T : Finset X) (a : X → ℕ) (R : ℕ),
      R = ∑ e ∈ T, a e ∧
      (∀ e, h / 8 ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e) ∧
      (∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ)) ∧
      ∃ (L : Finset (Fin R)) (z : Fin R → ℝ) (W : ℝ),
        W ≤ F h ∧ W + h * L.card = h * R ∧
        (∀ i ∈ L, 1 / 8 ≤ z i ∧ z i ≤ 1) ∧
        ∀ (u : ℝ) (J : Finset ℕ) (w s : ℕ → ℝ), 1 / 8 ≤ u → u ≤ 1 →
          (∀ j ∈ J, 0 ≤ w j ∧ u < s j) → (∑ j ∈ J, w j) ≤ 1 - u →
          (∀ t : ℝ, u ≤ t → t < 1 →
            (∑ j ∈ J, w j * (s j * (⌊t / s j⌋₊ : ℝ))) ≤ t - u) →
          108 * (h * ∑ i ∈ L with z i ≤ u, z i) +
            ((1 - ∑ j ∈ J, w j) * W + ∑ j ∈ J, w j * F (s j * h)) ≤ U) : False := by

  apply greedyRankWeightedDeficit F U hU hbnd hvan
  intro M hM h hh hself hs N
  obtain ⟨T, a, R, hR, ha, hcut, L, z, W, hW, hWeq, hz, hstep⟩ := hstage h hh
  have hr := weightedRankAverage L z R F U h M W hh hM hself hs hW hWeq hz hstep
  exact (greedyRankWeightedCut c F h hh T a R hR ha hcut N).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))

end RankingsWithoutFrequencies.Foundations.Choice
