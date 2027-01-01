module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbeStatement
public import Mathlib.Data.Multiset.Count

@[expose] public section

/-! # Reconstruction of strict-ranking menu tables from win counts -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- The number of indexed menu replies equal to each alternative. -/
def rankMenuWinCounts {I V : Type*} [Fintype I] [DecidableEq V]
    (replies : I → V) (v : V) : ℕ :=
  ((Finset.univ : Finset I).val.map replies).count v

/-- Tables of menu replies under one common strict ranking. The menu index
keeps repetitions and distinct slots with the same menu. -/
def rankMenuTables {I V : Type*} [LinearOrder V] (menus : I → RankMenu V) : Set (I → V) :=
  Set.range (fun r : Equiv.Perm V => fun i => rankMenuChoice r (menus i))

/-- Among all feasible reply tables, a strict-ranking table is uniquely determined
by its win counts. Feasibility means each reply is an element of its menu. -/
def RankMenuWinCountReconstruction (I V : Type*) [Fintype I] [Fintype V] [LinearOrder V] : Prop :=
  ∀ (menus : I → RankMenu V) (r : Equiv.Perm V) (replies : I → V),
    (∀ i, replies i ∈ (menus i).1) →
    rankMenuWinCounts replies = rankMenuWinCounts (fun i => rankMenuChoice r (menus i)) →
    replies = fun i => rankMenuChoice r (menus i)

/-- For `m` indexed menus on `n` alternatives, the realizable tables are bounded
by the number of multisets of size `m` on those alternatives. -/
def RankMenuTableCountBound (I V : Type*) [Fintype I] [Fintype V] [LinearOrder V] : Prop :=
  ∀ menus : I → RankMenu V,
    Nat.card (rankMenuTables menus) ≤ (Fintype.card V + Fintype.card I - 1).choose (Fintype.card I)

end RankingsWithoutFrequencies.Foundations.Choice
