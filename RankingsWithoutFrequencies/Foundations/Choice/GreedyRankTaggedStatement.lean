module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankNetworkExactStatement

@[expose] public section

/-! # One auxiliary label for each alternative -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankFlag RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

/-- An injection of rankings that identifies the edge events along each
path in both directions. Every ranking formed entirely of image edges
is itself in the image. -/
structure RankPathEmbedding (V W : Type*) [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] where
  map : Equiv.Perm V ↪ Equiv.Perm W
  copy : ∀ P z, ∃ i, ∀ Q,
    rankLowerSet (map Q) z = rankLowerSet (map P) z ↔ rankLowerSet Q i = rankLowerSet P i
  read : ∀ P i, ∃ z, ∀ Q,
    rankLowerSet (map Q) z = rankLowerSet (map P) z ↔ rankLowerSet Q i = rankLowerSet P i
  closed : ∀ R, (∀ z, ∃ P, rankLowerSet R z = rankLowerSet (map P) z) → ∃ P, map P = R

/-- Exact correspondence of all fitting laws under an edge-preserving
injection, including all empirical and greedy laws on every grid. -/
def RankPathEmbedding.PreservesFits {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (T : RankPathEmbedding V W) : Prop :=
  ∀ p : Equiv.Perm V → ℝ, IsProbVec p →
    let q := pushMass T.map p
    IsProbVec q ∧
    {v | IsProbVec v ∧ rankMenuMass v = rankMenuMass q} =
      pushMass T.map '' {u | IsProbVec u ∧ rankMenuMass u = rankMenuMass p} ∧
    ∀ K, (RankMenuGrid q K ↔ RankMenuGrid p K) ∧
      empiricalRankFits q K = pushMass T.map '' empiricalRankFits p K ∧
      greedyRankFits q K = pushMass T.map '' greedyRankFits p K

namespace RankTag

/-- Only the alternatives named as winners require comparisons. -/
noncomputable def active {V : Type*} [Fintype V] (req : Set (RankMenu V × V)) : Finset V :=
  univ.filter fun i => ∃ S, (S,i) ∈ req

end RankTag

/-- On n alternatives, any simultaneous winner test is represented
on exactly 2n labels by a disjoint binary comparison per distinct
requested winner. All unused comparisons hold automatically. Each
binary answer records the conjunction of all requests for that winner.
The embedding preserves the entire real, empirical and greedy fibers. -/
def GreedyRankTagged (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ req : Set (RankMenu V × V), ∃ T : RankPathEmbedding V (Label V),
    Fintype.card (Label V) = 2 * Fintype.card V ∧
    (∀ P i, rankMenuChoice (T.map P) (rankPairMenu (start i) (finish i)) = start i ↔
      ∀ S, (S,i) ∈ req → rankMenuChoice P S = i) ∧
    (∀ P, P ∈ simultaneousRankWinners req ↔
      T.map P ∈ simultaneousRankWinners (requests (RankTag.active req))) ∧
    (∀ P, P ∈ simultaneousRankWinners req ↔
      T.map P ∈ simultaneousRankWinners (requests univ)) ∧
    T.PreservesFits

/-- A single fixed test of n disjoint comparisons on 2n alternatives
at large optimum counts on least grids implies the exact ratio for all
simultaneous winner requirements on n alternatives. -/
def GreedyRankTaggedLimit (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ a : ℝ, RankFlag.Asymptotic (univ : Finset V) a →
    ∀ req : Set (RankMenu V × V),
      let E := simultaneousRankWinners req
      ∀ p, IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
        ∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p →
          ∃ g ∈ greedyRankFits p K, a * eventMass u E ≤ eventMass g E

universe u

/-- At each size, a single fixed system of disjoint pairs suffices for
the asymptotic test. Collectively these tests characterize exact ratios
for all finite simultaneous winner problems. -/
def GreedyRankFullPairsLimit : Prop :=
  ∀ a : ℝ,
    (∀ (V : Type u) [Fintype V] [LinearOrder V] [Nonempty V],
      RankFlag.Asymptotic (univ : Finset V) a) ↔
    ∀ (V : Type u) [Fintype V] [LinearOrder V] [Nonempty V] (req : Set (RankMenu V × V)),
      let E := simultaneousRankWinners req
      ∀ p, IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
        ∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p →
          ∃ g ∈ greedyRankFits p K, a * eventMass u E ≤ eventMass g E

end RankingsWithoutFrequencies.Foundations.Choice
