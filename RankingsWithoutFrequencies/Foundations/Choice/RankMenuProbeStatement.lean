module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuCore
public import RankingsWithoutFrequencies.Foundations.Choice.Winners
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTree

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Foundations.Sequence

variable {V : Type*} [LinearOrder V]

/-- A menu consisting of the two specified alternatives. -/
def rankPairMenu (a b : V) : RankMenu V := ⟨{a, b}, ⟨a, by simp⟩⟩

/-- The answer table of the designated fixed menus identifies the entire order. -/
def FixedRankMenusIdentify (family : Finset (RankMenu V)) : Prop :=
  ∀ r s : Equiv.Perm V, (∀ S ∈ family, rankMenuChoice r S = rankMenuChoice s S) → r = s

/-- A fixed family identifies every strict rank order exactly when it includes
the standalone menu of each pair. -/
def RankFixedMenuCriterion (n : ℕ) : Prop :=
  ∀ family : Finset (RankMenu (Fin (n + 1))),
    FixedRankMenusIdentify family ↔ ∀ a b : Fin (n + 1), a ≠ b → rankPairMenu a b ∈ family

/-- The exact number of distinct menus required in a fixed identifying family. -/
def RankFixedMenuBudget (n : ℕ) : Prop :=
  (∀ family : Finset (RankMenu (Fin (n + 1))),
    FixedRankMenusIdentify family → (n + 1).choose 2 ≤ family.card) ∧
  ∃ family : Finset (RankMenu (Fin (n + 1))),
    FixedRankMenusIdentify family ∧ family.card = (n + 1).choose 2

/-- Every run of an identifying adaptive strategy makes at least one query
for every adjacent rank pair. -/
def RankAdaptiveMenuLower (n : ℕ) (O : Type*) : Prop :=
  ∀ t : QueryTree (RankMenu (Fin (n + 1))) (Fin (n + 1)) O,
    Function.Injective (fun r : Equiv.Perm (Fin (n + 1)) => t.run (rankMenuChoice r)) →
    ∀ r : Equiv.Perm (Fin (n + 1)), n ≤ t.depth (rankMenuChoice r)

/-- A list-valued adaptive strategy identifies every strict order and attains
the same query count on every run. -/
def RankAdaptiveMenuUpper (n : ℕ) : Prop :=
  ∃ t : QueryTree (RankMenu (Fin (n + 1))) (Fin (n + 1)) (List (Fin (n + 1))),
    Function.Injective (fun r : Equiv.Perm (Fin (n + 1)) => t.run (rankMenuChoice r)) ∧
    ∀ r : Equiv.Perm (Fin (n + 1)), t.depth (rankMenuChoice r) = n

end RankingsWithoutFrequencies.Foundations.Choice
