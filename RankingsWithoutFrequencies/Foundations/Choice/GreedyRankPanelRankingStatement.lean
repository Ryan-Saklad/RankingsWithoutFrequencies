module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelCubeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFlowStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuRoundRobinBlocks

@[expose] public section

/-! # Missing histograms for rankings with binary priority blocks -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

namespace RankPanel.Cube

/-- Two alternatives per comparison, with blocks ordered by priority. -/
abbrev Ballot (I : Type*) := Equiv.Perm (I ×ₗ Bool)

variable {I : Type*} [LinearOrder I] [Fintype I]

/-- The actual menu choices in the two-alternative blocks. -/
def answers (r : Ballot I) (i : I) : Bool :=
  (ofLex (rankMenuChoice r (RankBlocks.menu i))).2

/-- An orientation and its simultaneous reversal. -/
def paired (x : I → Bool) (i : I) (k : Fin 2) : Bool :=
  if k = 0 then x i else !x i

/-- Two equally likely rankings promoting opposite favorites in every block. -/
def pairedLaw (x : I → Bool) : Ballot I → ℝ :=
  pushMass (RankBlocks.ranking (paired x)) (uniformVec (Fin 2))

/-- The reference menu table is obtained from a two-person population. -/
def reference (I : Type*) [LinearOrder I] [Fintype I] : Ballot I → ℝ :=
  pairedLaw (fun _ => true)

/-- Every probability law reproducing the complete menu table. -/
def fits (I : Type*) [LinearOrder I] [Fintype I] : Set (Ballot I → ℝ) :=
  {p | IsProbVec p ∧ rankMenuMass p = rankMenuMass (reference I)}

/-- Possible laws of the vector of the designated menu choices. -/
def projected (K : Set (Ballot I → ℝ)) (p : (I → Bool) → ℝ) : Prop :=
  ∃ w ∈ K, pushMass answers w = p

end RankPanel.Cube

open RankPanel.Cube

/-- All fitting ranking laws give precisely the comparison laws with
fair individual bits. Mixtures of greedy fits give precisely the laws
invariant under reversal. Both have the sharp missing-panel risks. -/
def GreedyRankPanelRanking {I : Type*} [LinearOrder I] [Fintype I] [Nonempty I]
    (π : I → ℝ) : Prop :=
  let greedy := convexHull ℝ (greedyRankFits (reference I) 2)
  IsProbVec (reference I) ∧ RankMenuGrid (reference I) 2 ∧
  (∀ i : I, ∀ a : Bool,
    rankMenuMass (reference I) (RankBlocks.menu i) (toLex (i,a)) = 1/2) ∧
  (∀ p, projected (fits I) p ↔ Fair p) ∧
  (∀ p, projected greedy p ↔ RankPanel.Cube.Symmetric p) ∧
  GreedyRankPanelCube π (projected (fits I)) ∧
  GreedyRankPanelCube π (projected greedy)

end RankingsWithoutFrequencies.Foundations.Choice

end
