module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParityLaws
import Mathlib.Tactic

@[expose] public section

/-! # Order 2k cannot identify all extreme fits to order k -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability RankPairParity RankPanel.Cube

/-- Equal joint reports define the same constraint set. -/
theorem SameRankReports.fits_eq {V : Type*} [Fintype V] [LinearOrder V]
    {p q : Equiv.Perm V → ℝ} {k : ℕ} (h : SameRankReports k p q) :
    {w | IsProbVec w ∧ SameRankReports k p w} = {w | IsProbVec w ∧ SameRankReports k q w} := by
  ext w
  exact ⟨fun hw => ⟨hw.1, fun a ha => (h a ha).symm.trans (hw.2 a ha)⟩,
    fun hw => ⟨hw.1, fun a ha => (h a ha).trans (hw.2 a ha)⟩⟩

/-- The two uniform parity laws are extreme fits to the same order-k data.
The full menu family still fails to separate them at order 2k. -/
theorem greedyRankIdentifyParity : GreedyRankIdentifyParity := by
  intro k
  let I := Fin (2*k+1)
  have size : Fintype.card I = 2*k+1 := Fintype.card_fin _
  have shared : SameRankReports (2*k) (law true : Ballot I → ℝ) (law false) :=
    law_reports (by omega)
  have small : SameRankReports k (law true : Ballot I → ℝ) (law false) :=
    fun a ha => shared a (by omega)
  refine ⟨law true, law false, ?_, ?_, shared, law_gap, law_atom size true, law_atom size false⟩
  · exact (law_face true).extreme size.le (law_prob true)
  · rw [small.fits_eq]
    exact (law_face false).extreme size.le (law_prob false)

end RankingsWithoutFrequencies.Foundations.Choice
