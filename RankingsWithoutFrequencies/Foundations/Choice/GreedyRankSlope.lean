module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeGrid
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeProduct
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort

/-! # Adaptive comparison counts from finite-field slopes -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch RankSlope
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The finite-field construction applies to any ordered finite name set
with room for the grid and any requested fixed additional rankings. -/
theorem greedyRankSlopeFamily : GreedyRankSlopeFamily V := by
  intro p b s k room
  obtain ⟨pp,hb,bp,sp,sk,gridSize,extra⟩ := room
  obtain ⟨prime,d,hprime,hd,card⟩ := (isPrimePow_nat_iff p).mp pp
  let : Fact (Nat.Prime prime) := ⟨hprime⟩
  let F := GaloisField prime d
  let : Fintype F := Fintype.ofFinite _
  let : LinearOrder F := LinearOrder.lift' (Fintype.equivFin F) (Fintype.equivFin F).injective
  have fp : Fintype.card F = p := (Nat.card_eq_fintype_card (α := F)).symm.trans
    ((GaloisField.card prime d hd.ne').trans card)
  obtain ⟨u⟩ : Nonempty (Fin b ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,fp]; exact bp)
  obtain ⟨slope⟩ : Nonempty (Fin s ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,fp]; exact sp)
  have nz : ∃ i, u i ≠ 0 := by
    by_contra! all
    have bad := u.injective ((all ⟨0,by omega⟩).trans (all ⟨1,by omega⟩).symm)
    simp at bad
  let D := Fin (Fintype.card V - p*b)
  let X := (F ×ₗ Fin b) ⊕ₗ D
  have count : Fintype.card X = Fintype.card V := by
    simp only [X,D,Fintype.card_lex,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,fp]
    omega
  let e := (monoEquivOfFin X count).symm.trans (monoEquivOfFin V rfl)
  let P := F → Equiv.Perm (Fin b)
  have options : Fintype.card P = (Nat.factorial b)^p := by
    simp only [P,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,fp]
  let r (j : Fin s) (z : P) := board u e (slope j) z
  have separate (j l : Fin s) (a z : P) (h : r j a = r l z) : j = l ∧ a = z := by
    have eq := board_injective u e nz h
    exact ⟨slope.injective eq.1,eq.2⟩
  have key (i : V × V) (j l : Fin s) (a a' z z' : P)
      (left : rankComparisonBit (r j a) i ≠ rankComparisonBit (r j a') i)
      (right : rankComparisonBit (r l z) i ≠ rankComparisonBit (r l z') i) : j = l :=
    slope.injective (board_unique u e i left right)
  have h := product_population rankComparisonBit r separate key
    (show Fintype.card (Fin s) ≤ k by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin,options,Fintype.card_perm])
  obtain ⟨H,size,members,hard⟩ := h
  refine ⟨H,?_,members,?_⟩
  · rw [size,options,Fintype.card_fin,← pow_mul]
  · intro t q T paths
    convert hard t q T paths using 3

/-- Every exact deterministic weak-recovery strategy satisfies the slope count. -/
theorem greedyRankSlope : GreedyRankSlope V := by
  intro p b s k t q room W all plan
  obtain ⟨T,paths,solve⟩ := plan
  obtain ⟨H,size,members,hard⟩ := greedyRankSlopeFamily p b s k room
  have bound := hard t q T (fun A _ => paths (reply rankComparisonBit A))
  rw [filter_true_of_mem (fun A ha => solve A (all A (members A ha))),size] at bound
  exact bound

end RankingsWithoutFrequencies.Foundations.Choice
