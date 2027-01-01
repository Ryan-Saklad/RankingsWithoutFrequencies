module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionPack
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionNetwork
import Mathlib.Tactic

@[expose] public section

/-! # Exact empirical endpoints for simultaneous menu winners

Turansick (2026), *Revealing structured heterogeneity*, Proposition 1
and footnote 9, treats path-complete classes specified by edge deletion.
Theorem 5* gives general sharp probability bounds for a submodel. Here
two integral networks supply empirical attainments for the path-complete
class and its complement. See <https://arxiv.org/pdf/2610.20441v1#page=13>.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability RankPrefix
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- Optimizing the flow of marked prefixes reaches the exact endpoint in either
problem. The winner condition may be any restriction on individual edges. -/
theorem rankPrefixEndpoint (ok : V → Finset V → Prop) (upper : Bool)
    (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (K : ℕ) (hK : 0 < K) (grid : RankMenuGrid p K) :
    ∃ q ∈ empiricalRankFits p K, ∀ w : Equiv.Perm V → ℝ,
      IsProbVec w → rankMenuMass w = rankMenuMass p →
      eventMass w (target ok upper) ≤ eventMass q (target ok upper) := by
  obtain ⟨f, flow, loads⟩ := exists_integralRankFlow p hp K grid
  obtain ⟨g, J, feas, best⟩ := RankPrefix.maximum ok upper f flow
  obtain ⟨q, fit, count⟩ := empirical ok flow feas hK loads
  refine ⟨q, fit, ?_⟩
  intro w hw reports
  have same := (rankEdgeMass_eq_iff w p).mpr fun S i => congrFun (congrFun reports S) i
  have val := best w hw fun i A => by rw [same, loads]
  exact le_of_mul_le_mul_left (val.trans count) (Nat.cast_pos.mpr hK)

/-- An arbitrary conjunction of menu winners and its negation each have
an optimal K-person reconstruction at every admissible grid size K. -/
theorem rankMenuConjunctionBounds : RankMenuConjunctionBounds V := by
  intro p hp K hK grid req
  obtain ⟨hi, fitHi, high⟩ := rankPrefixEndpoint (permitted req) true p hp K hK grid
  obtain ⟨lo, fitLo, low⟩ := rankPrefixEndpoint (permitted req) false p hp K hK grid
  have h : target (permitted req) true = simultaneousRankWinners req := by
    ext r
    simp [RankPrefix.target, permitted_iff]
  have l : target (permitted req) false = (simultaneousRankWinners req)ᶜ := by
    ext r
    simp [RankPrefix.target, permitted_iff]
  rw [h] at high
  rw [l] at low
  refine ⟨lo, fitLo, hi, fitHi, ?_⟩
  intro w hw reports
  have lower := low w hw reports
  rw [eventMass_compl_eq hw, eventMass_compl_eq (empiricalRankFits_prob hK fitLo)] at lower
  exact ⟨by linarith, high w hw reports⟩

end RankingsWithoutFrequencies.Foundations.Choice
