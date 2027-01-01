module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- Five strands initially carry two double packets, one single packet and two blanks. -/
def fiveWeight : Fin 5 → ℕ := ![2, 2, 1, 0, 0]

/-- A loaded proper subset uses at most two units for one or two strands,
and three units for three or four strands. -/
def fiveBudget (G : Finset (Fin 5)) : ℕ :=
  if G.card = 0 then 0 else if G.card = 5 then 5 else max 2 (min 3 G.card)

/-- At every gate the incoming packet load fits. The next assignment is a
permutation of the current one, changing only the strands in the gate. -/
def FiveRoute (a : Fin 5 → ℕ) : List (Finset (Fin 5)) → Prop
  | [] => True
  | G :: gs => (∑ i ∈ G, a i) ≤ fiveBudget G ∧
      ∃ σ : Equiv.Perm (Fin 5), (∀ i, i ∉ G → σ i = i) ∧ FiveRoute (a ∘ σ) gs

/-- Every finite gate sequence admits a routing of all five units. -/
def FiveRouteExists : Prop :=
  ∀ gs : List (Finset (Fin 5)), ∃ τ : Equiv.Perm (Fin 5), FiveRoute (fiveWeight ∘ τ) gs

end RankingsWithoutFrequencies.Foundations.Choice
