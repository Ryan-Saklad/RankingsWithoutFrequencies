module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersStatement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Nonadaptive evaluation of a block of comparison layers -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset
open scoped Classical

variable {n : ℕ} {V : Type*}

/-- Every pair of labels which could arrive together at a gate in this
layer. The two sets at each gate come from the preceding layer. -/
noncomputable def SortLayer.inputPairs (l : SortLayer n) (a : Fin n → Finset V) :
    Finset (V × V) :=
  univ.biUnion fun i => a (l i).1 ×ˢ a (l i).2.1

/-- Propagate the possible labels at each wire and collect the comparisons
needed along the way. This calculation uses no oracle answers. -/
noncomputable def sortBlockState (L : List (SortLayer n)) (x : Fin n → V) :
    (Fin n → Finset V) × Finset (V × V) :=
  L.foldl (fun s l =>
    (fun i => s.1 (l i).1 ∪ s.1 (l i).2.1, s.2 ∪ l.inputPairs s.1))
    (fun i => {x i}, ∅)

/-- Initial labels with a path to the given output wire. -/
noncomputable def sortBlockAncestors (L : List (SortLayer n)) (x : Fin n → V) :
    Fin n → Finset V :=
  (sortBlockState L x).1

/-- A single set of comparisons sufficient for the entire block. -/
noncomputable def sortBlockQueries (L : List (SortLayer n)) (x : Fin n → V) :
    Finset (V × V) :=
  (sortBlockState L x).2

/-- A block of depth `h` can be executed with one query of at most
`n * (4^h - 1) / 3` ordered pairs, in particular at most `n` at depth one.
Every output depends only on comparisons among its at most `2^h` initial
ancestors. This holds for arbitrary comparison bits and repeated labels. -/
def SortBlockSimulation (V : Type*) : Prop :=
  ∀ {n : ℕ} (L : List (SortLayer n)) (x : Fin n → V),
    (∀ i, (sortBlockAncestors L x i).card ≤ 2 ^ L.length ∧
      ∀ f g : V × V → Bool,
        Set.EqOn f g ↑(sortBlockAncestors L x i ×ˢ sortBlockAncestors L x i) →
        runLayers f L x i = runLayers g L x i) ∧
    3 * (sortBlockQueries L x).card + n ≤ n * 4 ^ L.length ∧
    (L.length ≤ 1 → (sortBlockQueries L x).card ≤ n) ∧
    ∀ f : V × V → Bool,
      runLayers (parallelBits f (sortBlockQueries L x)) L x = runLayers f L x

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
