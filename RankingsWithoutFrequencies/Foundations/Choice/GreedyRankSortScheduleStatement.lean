module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersStatement
public import Mathlib.Data.List.Induction

@[expose] public section

/-! # Scheduling comparator lists at their critical-path depth

A pair of wire indices denotes a comparator. Its first output is the minimum
and its second output the maximum. The pairs can be in either order and a
self-comparison is allowed. The depth recurrence uses the two wire times as
in the AKS formalization of comparator networks (girving/aks,
`AKS/Sort/Depth.lean`). A gate assigned time `k + 1` occupies layer `k`. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

namespace SortSchedule

variable {n : ℕ} {V : Type*}

/-- Sequential action of one comparator, preserving all other wires. -/
def execStep [LinearOrder V] (x : Fin n → V) (c : Fin n × Fin n) (i : Fin n) : V :=
  if i = c.1 then min (x c.1) (x c.2)
  else if i = c.2 then max (x c.1) (x c.2) else x i

/-- Execute all comparisons in list order. -/
def exec [LinearOrder V] (cs : List (Fin n × Fin n)) (x : Fin n → V) : Fin n → V :=
  cs.foldl execStep x

/-- The zero-based slot is the first time both inputs are available. -/
def slot (s : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) : ℕ :=
  max (s.1 c.1) (s.1 c.2)

/-- Advance both wire times to the end of the selected layer and update the
maximum completion time. -/
def depthStep (s : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) : (Fin n → ℕ) × ℕ :=
  let t := slot s c + 1
  (Function.update (Function.update s.1 c.1 t) c.2 t, max s.2 t)

/-- The largest completion time, starting with every input available at zero. -/
def depth (cs : List (Fin n × Fin n)) : ℕ :=
  (cs.foldl depthStep (fun _ => 0, 0)).2

/-- A layer made of idle wires and disjoint pairs, with no fan-out to other
wires. Each pair has the same two inputs and complementary outputs. -/
def IsPairLayer (l : SortLayer n) : Prop :=
  ∀ i, l i = (i, i, true) ∨ ∃ a b, a ≠ b ∧ (i = a ∨ i = b) ∧
    l a = (a, b, true) ∧ l b = (a, b, false)

/-- A wire passes through untouched when it copies itself and no other
output reads it. -/
def Idle (l : SortLayer n) (i : Fin n) : Prop :=
  l i = (i, i, true) ∧ ∀ j, j ≠ i → (l j).1 ≠ i ∧ (l j).2.1 ≠ i

/-- Replace the two designated output gates of a layer. -/
def install (l : SortLayer n) (c : Fin n × Fin n) : SortLayer n :=
  fun i => if i = c.1 then (c.1, c.2, true)
    else if i = c.2 then (c.1, c.2, false) else l i

/-- Each slot initially copies all input wires. -/
def emptyPlan (n : ℕ) : ℕ → SortLayer n := fun _ i => (i, i, true)

/-- Place a gate at time `k`, leaving all other layers unchanged. -/
def insertGate (A : ℕ → SortLayer n) (k : ℕ) (c : Fin n × Fin n) : ℕ → SortLayer n :=
  fun d => if d = k then install (A d) c else A d

/-- Store wire times, the maximum finish time and the entire gate schedule. -/
abbrev State (n : ℕ) := ((Fin n → ℕ) × ℕ) × (ℕ → SortLayer n)

/-- Place the next comparator in the first free layer on both wires. -/
def advance (s : State n) (c : Fin n × Fin n) : State n :=
  (depthStep s.1 c, insertGate s.2 (slot s.1 c) c)

/-- Compile the list into a schedule with all unused wires left idle. -/
def schedule (cs : List (Fin n × Fin n)) : State n :=
  cs.foldl advance ((fun _ => 0, 0), emptyPlan n)

/-- The schedule up to its maximum finish time, in execution order. -/
def layers (cs : List (Fin n × Fin n)) : List (SortLayer n) :=
  (List.range (depth cs)).map (schedule cs).2

/-- A uniform family of sorting comparator lists with logarithmic critical
depth. Ordered output alone suffices because comparators preserve all inputs. -/
def LogDepthNetworks (V : Type*) [LinearOrder V] (D : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ cs : List (Fin n × Fin n), depth cs ≤ D * Nat.clog 2 n ∧
    ∀ x : Fin n → V, Monotone (exec cs x)

end SortSchedule

open SortSchedule

/-- Critical-path depth is realized by a fixed list of disjoint comparison
layers that computes the same output as the sequential network on all inputs. -/
def ComparatorDepthSchedule : Prop :=
  ∀ (n : ℕ) (cs : List (Fin n × Fin n)), (layers cs).length = depth cs ∧
    (∀ l ∈ layers cs, IsPairLayer l) ∧
    ∀ (V : Type*) [LinearOrder V] (x : Fin n → V),
      runLayers (fun z => decide (z.1 ≤ z.2)) (layers cs) x = exec cs x

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
