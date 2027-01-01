module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParityMoments
import Mathlib.Tactic

@[expose] public section

/-! # Extreme fits on either parity class of binary blocks -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPairParity

open Finset RankPanel.Cube RankBlocks
open RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision
open scoped Classical

variable {I : Type*} [Fintype I] [LinearOrder I] {k : ℕ}

/-- Only block rankings with the prescribed response parity receive positive weight. -/
def OnParity (c : ℝ) (p : Ballot I → ℝ) : Prop :=
  ∀ r, 0 < p r → promote (answers r) = r ∧ signs univ (answers r) = c

variable {p q : Ballot I → ℝ} {c : ℝ}

theorem OnParity.restore (face : OnParity c p) (hp : IsProbVec p) :
    pushMass promote (pushMass answers p) = p := by
  rw [pushMass_comp]
  conv => rhs; rw [← pushMass_id p]
  funext r
  unfold pushMass
  refine sum_congr rfl fun s _ => ?_
  rcases (hp.1 s).eq_or_lt with hs | hs
  · simp [← hs]
  · simp only [Function.comp_apply, (face s hs).1, id_eq]

theorem OnParity.complement (face : OnParity c p) (hp : IsProbVec p) (S : Finset I) :
    expectation p (fun r => signs S (answers r)) =
      c * expectation p (fun r => signs Sᶜ (answers r)) := by
  rw [← expectation_const_mul, expectation, expectation]
  refine sum_congr rfl fun r _ => ?_
  rcases (hp.1 r).eq_or_lt with hr | hr
  · simp [← hr]
  · rw [signs_compl S, (face r hr).2]

/-- On a single parity class, all sign moments are fixed by those through
order k as soon as at most 2k+1 bits are present. -/
theorem OnParity.unique (size : Fintype.card I ≤ 2*k+1) (left : OnParity c p)
    (right : OnParity c q) (hp : IsProbVec p) (hq : IsProbVec q)
    (fit : SameRankReports k p q) : p = q := by
  have eq : pushMass answers p = pushMass answers q := by
    apply push_eq_of_signs
    intro S
    by_cases small : S.card ≤ k
    · exact read_signs fit S small
    have rest : Sᶜ.card ≤ k := by rw [card_compl]; omega
    rw [left.complement hp S, right.complement hq S, read_signs fit Sᶜ rest]
  rw [← left.restore hp, ← right.restore hq, eq]

/-- Every choice of weights within either parity class is an extreme fit to
its own reports of order k, for any number of bits at most 2k+1. -/
theorem OnParity.extreme (size : Fintype.card I ≤ 2*k+1)
    (face : OnParity c p) (hp : IsProbVec p) :
    p ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ := by
  refine ⟨⟨hp,fun _ _ => rfl⟩, ?_⟩
  intro w hw u hu segment
  obtain ⟨a,b,ha,hb,_,mix⟩ := segment
  have other : OnParity c w := by
    intro r pos
    apply face
    rw [← mix, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos ha pos) (mul_nonneg hb.le (hu.1.1 r))
  exact (face.unique size other hp hw.1 hw.2).symm

end RankingsWithoutFrequencies.Foundations.Choice.RankPairParity

end
