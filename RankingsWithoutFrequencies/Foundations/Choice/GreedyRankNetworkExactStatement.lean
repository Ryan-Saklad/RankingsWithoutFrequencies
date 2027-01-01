module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankNetworkLiftStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotStabilityStatement

@[expose] public section

/-! # Exact agreement of the network and ranking optima -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset LinearFlowCut RankPrefix
open scoped Classical

open RankingsWithoutFrequencies.Foundations.Probability RankPivot

namespace RankFlag

variable {I X : Type*} [Fintype I] [LinearOrder I] [LinearOrder X]

/-- Integral unit paths represented by their edge sets. -/
abbrev Route (src dst : I → X) (s t : X) :=
  {S : Finset I // S.Nonempty ∧ Conserved src dst s t (fun e => if e ∈ S then 1 else 0) 1}

/-- The resources used by a unit path. -/
def arcs {src dst : I → X} {s t : X} (P : Route src dst s t) :
    {S : Finset I // S.Nonempty} := ⟨P.val,P.property.1⟩

/-- A successful unit path avoids every mark. -/
def allowed {src dst : I → X} {s t : X} (bad : Finset I) : Set (Route src dst s t) :=
  {P | ∀ e ∈ bad, e ∉ P.val}

end RankFlag

open RankFlag

/-- For a positive conserved population on a finite acyclic network,
one complete menu table works for all choices of forbidden arcs at once.
Its unrestricted optimum is the maximum feasible passing flow, including
against arbitrary real laws with the same menu reports. Its greedy optimum
is the best full-width extraction score on the original network. -/
def GreedyRankNetworkExact (I X : Type*) [Fintype I] [LinearOrder I] [LinearOrder X] : Prop :=
  ∀ (src dst : I → X) (s t : X), s ≠ t → (∀ e, src e < dst e) →
    (∀ x, s ≤ x ∧ x ≤ t) → (∀ x, x ≠ t → ∃ e, src e = x) →
    ∀ c K, Conserved src dst s t c K → 0 < K →
    ∃ p : Equiv.Perm (Label I) → ℝ, IsProbVec p ∧ RankMenuGrid p K ∧
      ∀ bad : Finset I,
        let E := simultaneousRankWinners (requests bad)
        let J := best arcs (allowed (src := src) (dst := dst) (s := s) (t := t) bad) c
        ∃ k f, Conserved src dst s t f k ∧ f ≤ c ∧ (∀ e ∈ bad, f e = 0) ∧
          (∀ g n, Conserved src dst s t g n → g ≤ c → (∀ e ∈ bad, g e = 0) → n ≤ k) ∧
          ∃ w ∈ empiricalRankFits p K, ∃ v ∈ greedyRankFits p K,
            (K : ℝ) * eventMass w E = k ∧
            (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
            (K : ℝ) * eventMass v E = J ∧
            ∀ u ∈ greedyRankFits p K, eventMass u E ≤ eventMass v E

/-- A lower guarantee in the large-optimum regime, tested only for
the marked disjoint binary comparisons at the least grid denominator.
The threshold can depend on the fixed labels, marks and tolerance. -/
def RankFlag.Asymptotic {I : Type*} [Fintype I] [LinearOrder I]
    (bad : Finset I) (a : ℝ) : Prop :=
  let E := simultaneousRankWinners (requests bad)
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p, IsProbVec p → ∀ K : ℕ, 0 < K →
    RankMenuGrid p K → (∀ D, RankMenuGrid p D → K ∣ D) →
    ∀ w ∈ empiricalRankFits p K,
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) →
      (N : ℝ) ≤ K * eventMass w E →
      ∃ g ∈ greedyRankFits p K, (a-ε) * eventMass w E ≤ eventMass g E

/-- Any asymptotic ratio on disjoint binary comparisons gives the same
exact ratio on every finite conservative acyclic network with the same
arc labels and marks. No lower bound on the network optimum is needed. -/
def GreedyRankNetworkLimit (I X : Type*) [Fintype I] [LinearOrder I] [LinearOrder X] : Prop :=
  ∀ (bad : Finset I) (a : ℝ), RankFlag.Asymptotic bad a →
    ∀ (src dst : I → X) (s t : X), s ≠ t → (∀ e, src e < dst e) →
      (∀ x, s ≤ x ∧ x ≤ t) → (∀ x, x ≠ t → ∃ e, src e = x) →
      ∀ c K, Conserved src dst s t c K → 0 < K →
      ∀ f n, Conserved src dst s t f n → f ≤ c → (∀ e ∈ bad, f e = 0) →
        a * n ≤ (best arcs (allowed (src := src) (dst := dst) (s := s) (t := t) bad) c : ℝ)

end RankingsWithoutFrequencies.Foundations.Choice
