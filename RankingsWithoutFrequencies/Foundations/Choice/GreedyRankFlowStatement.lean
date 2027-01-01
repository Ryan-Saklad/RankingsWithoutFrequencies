module

public import RankingsWithoutFrequencies.Foundations.Choice.IntegralRankFlowStatement
public import RankingsWithoutFrequencies.Foundations.Choice.UniformRankMenuSeedStatement
public import RankingsWithoutFrequencies.Foundations.Decision.Expectation
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-! # Greedy decompositions of ranking flows

Caradonna and Turansick, *Identification in Stochastic Choice* (2026),
<https://arxiv.org/pdf/2602.19950#page=56>, call the outputs ordered path
decompositions. Proposition 3 shows they can omit an extreme point.
The integral formulation records a positive path of weight m/K by listing
m consecutive copies. One cannot change paths until an edge is exhausted.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Every separate menu probability is an integer multiple of 1/K. -/
def RankMenuGrid (p : Equiv.Perm V → ℝ) (K : ℕ) : Prop :=
  ∀ S i, ∃ m : ℕ, (K : ℝ) * rankMenuMass p S i = m

/-- After taking a unit of the first ranking path, repeat it if all its edges
are still represented in the tail. The condition is imposed at every step. -/
inductive IsGreedyRankSeed : (K : ℕ) → (Fin K → Equiv.Perm V) → Prop
  | nil : IsGreedyRankSeed 0 Fin.elim0
  | cons {K : ℕ} {tail : Fin K → Equiv.Perm V} (r : Equiv.Perm V)
      (greedy : IsGreedyRankSeed K tail)
      (repeat_if_positive :
        (∀ i, 0 < ∑ k, rankPathEdge (tail k) i (rankLowerSet r i)) →
          ∃ k, k.val = 0 ∧ tail k = r) :
      IsGreedyRankSeed (K + 1) (Fin.cons r tail)

/-- Empirical laws of K equally likely rankings reproducing the given menu shares. -/
def empiricalRankFits (p : Equiv.Perm V → ℝ) (K : ℕ) : Set (Equiv.Perm V → ℝ) :=
  {q | ∃ seed : Fin K → Equiv.Perm V,
    q = pushMass seed (uniformVec (Fin K)) ∧ rankMenuMass q = rankMenuMass p}

/-- Empirical fits obtained by exhausting each selected path before switching. -/
def greedyRankFits (p : Equiv.Perm V → ℝ) (K : ℕ) : Set (Equiv.Perm V → ℝ) :=
  {q | ∃ seed : Fin K → Equiv.Perm V, IsGreedyRankSeed K seed ∧
    q = pushMass seed (uniformVec (Fin K)) ∧ rankMenuMass q = rankMenuMass p}

/-- Any two supported rankings use a common edge of mass 1/K. Including
equal rankings requires each supported path to contain an edge of that mass. -/
def RankUnitIntersections (p : Equiv.Perm V → ℝ) (K : ℕ) : Prop :=
  ∀ r s, 0 < p r → 0 < p s → ∃ i, rankLowerSet r i = rankLowerSet s i ∧
    (K : ℝ) * rankEdgeMass p i (rankLowerSet r i) = 1

/-- A mixture of greedy fits dominates the target law pointwise at fraction 1/K,
and therefore lies within 1 − 1/K in total variation. For any specified
nonnegative payoff, one greedy fit achieves at least 1/K of its expectation. -/
def GreedyRankApproximation (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    (∃ q ∈ convexHull ℝ (greedyRankFits p K), IsProbVec q ∧ rankMenuMass q = rankMenuMass p ∧
      (∀ r, p r * (K : ℝ)⁻¹ ≤ q r) ∧ totalVariation p q ≤ 1 - (K : ℝ)⁻¹) ∧
    ∀ u : Equiv.Perm V → ℝ, (∀ r, 0 ≤ u r) →
      ∃ q ∈ greedyRankFits p K, expectation p u * (K : ℝ)⁻¹ ≤ expectation q u

/-- The worst distance is attained precisely when supported paths meet pairwise
at edges carrying one unit. The criterion agrees for greedy and empirical mixtures. -/
def GreedyRankEquality (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 1 < K → RankMenuGrid p K →
    ((∀ q ∈ convexHull ℝ (greedyRankFits p K),
        1 - (K : ℝ)⁻¹ ≤ totalVariation p q) ↔ RankUnitIntersections p K) ∧
    ((∀ q ∈ convexHull ℝ (empiricalRankFits p K),
        1 - (K : ℝ)⁻¹ ≤ totalVariation p q) ↔ RankUnitIntersections p K)

/-- With at least two seed values, pairwise unit intersections require at
least 2K positive ranking masses. Equality requires equal weights. -/
def GreedyRankSupport (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 1 < K → RankUnitIntersections p K →
    let S := Finset.univ.filter (fun r => 0 < p r)
    2 * K ≤ S.card ∧ (S.card = 2 * K → ∀ r ∈ S, (2 * (K : ℝ)) * p r = 1)

/-- Each path has only one edge per alternative. This gives a lower bound
on the alphabet at equality, sharper for minimum support. In the latter case
any signed law on that support with the same separate reports is identical. -/
def GreedyRankSize (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 1 < K → RankUnitIntersections p K →
    K < Fintype.card V ∧
    ((Finset.univ.filter fun r => 0 < p r).card = 2 * K →
      2 * K ≤ Fintype.card V + 1 ∧
      ∀ q : Equiv.Perm V → ℝ, (∀ r, p r = 0 → q r = 0) → rankMenuMass q = rankMenuMass p →
        q = p)

/-- Intersections in the first two deletion steps can be covered by
one edge, as can intersections in the last two. At least K + 3 alternatives
are necessary, and at least 2K + 1 when there are 2K supported orders. -/
def GreedyRankInteriorSize (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 1 < K → RankUnitIntersections p K →
    K + 3 ≤ Fintype.card V ∧
    ((Finset.univ.filter fun r => 0 < p r).card = 2 * K →
      2 * K + 1 ≤ Fintype.card V ∧
      ∀ q : Equiv.Perm V → ℝ, (∀ r, p r = 0 → q r = 0) → rankMenuMass q = rankMenuMass p →
        q = p)

/-- For K ≥ 2, pairwise unit intersections require at least K + 4 labels.
When there are exactly 2K supported orders, at least 2K + 2 labels are
necessary and even signed weights on that support are identified. -/
def GreedyRankEndpointSize (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 1 < K → RankUnitIntersections p K →
    K + 4 ≤ Fintype.card V ∧
    ((Finset.univ.filter fun r => 0 < p r).card = 2 * K →
      2 * K + 2 ≤ Fintype.card V ∧
      ∀ q : Equiv.Perm V → ℝ, (∀ r, p r = 0 → q r = 0) → rankMenuMass q = rankMenuMass p →
        q = p)

end RankingsWithoutFrequencies.Foundations.Choice
