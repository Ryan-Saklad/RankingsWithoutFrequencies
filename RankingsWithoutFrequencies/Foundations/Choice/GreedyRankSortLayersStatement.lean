module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSortStatement
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Sorting by layers of two-input gates

An output wire chooses the lesser or the greater of the values on two
input wires. The same input may feed any number of gates. Layer lists
are in execution order. This includes the usual layers of disjoint
comparators of Ajtai, Komlós and Szemerédi, *Sorting in c log n parallel
steps* (1983), with idle wires reading their own input twice.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

/-- Each output specifies its two inputs and a bit selecting the minimum
when true and the maximum when false. -/
abbrev SortLayer (n : ℕ) := Fin n → Fin n × Fin n × Bool

variable {n : ℕ} {V : Type*}

/-- Apply a layer, using the oracle bit for the ordered pair of inputs. -/
def SortLayer.apply (L : SortLayer n) (f : V × V → Bool) (x : Fin n → V) (i : Fin n) : V :=
  if f (x (L i).1, x (L i).2.1) = (L i).2.2 then x (L i).1 else x (L i).2.1

/-- Execute the list of layers with the same comparison oracle throughout. -/
def runLayers (f : V × V → Bool) (L : List (SortLayer n)) (x : Fin n → V) : Fin n → V :=
  L.foldl (fun y l => SortLayer.apply l f y) x

@[simp] theorem runLayers_nil (f : V × V → Bool) (x : Fin n → V) :
    runLayers f [] x = x := rfl

@[simp] theorem runLayers_cons (f : V × V → Bool) (l : SortLayer n)
    (L : List (SortLayer n)) (x : Fin n → V) :
    runLayers f (l :: L) x = runLayers f L (SortLayer.apply l f x) := rfl

theorem runLayers_append (f : V × V → Bool) (L M : List (SortLayer n)) (x : Fin n → V) :
    runLayers f (L ++ M) x = runLayers f M (runLayers f L x) := by
  simp only [runLayers, List.foldl_append]

/-- A uniform logarithmic depth bound for sorting networks on `V`.
Input names may repeat. The output is ordered by the hidden permutation
and contains every input name at least once. -/
def LogDepthSort (V : Type*) [LinearOrder V] (D : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ L : List (SortLayer n), L.length ≤ D * Nat.clog 2 n ∧
    ∀ (r : Equiv.Perm V) (x : Fin n → V),
      Monotone (r ∘ runLayers (rankComparisonBit r) L x) ∧
      Set.range x ⊆ Set.range (runLayers (rankComparisonBit r) L x)

/-- A logarithmic-depth sorting network suffices for the parallel
comparison bound at every subset and every positive width multiplier. -/
def ParallelSortFromLayers (V : Type*) [LinearOrder V] : Prop :=
  ∀ {D : ℕ}, LogDepthSort V D → ∃ C : ℝ, 0 < C ∧ ParallelSort V C

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
