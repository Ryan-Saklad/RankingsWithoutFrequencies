module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelRankingStatement

@[expose] public section

/-! # Sharpness of joint identification for extreme ranking laws -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- On 2k+1 binary blocks two laws at opposite endpoints of total variation
are both extreme for the same order-k reports, and agree through order 2k.
Each law uses equal positive masses of size 1/2^(2k). -/
def GreedyRankIdentifyParity : Prop :=
  ∀ k : ℕ, ∃ p q : RankPanel.Cube.Ballot (Fin (2*k+1)) → ℝ,
    p ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ ∧
    q ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ ∧
    SameRankReports (2*k) p q ∧ totalVariation p q = 1 ∧
    (∀ r, 0 < p r → p r = ((2:ℝ)^(2*k))⁻¹) ∧
    (∀ r, 0 < q r → q r = ((2:ℝ)^(2*k))⁻¹)

end RankingsWithoutFrequencies.Foundations.Choice
