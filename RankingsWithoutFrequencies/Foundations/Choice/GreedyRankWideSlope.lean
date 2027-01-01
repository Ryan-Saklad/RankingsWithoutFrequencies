module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSlopeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideEntropy
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeChosen
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Sort

@[expose] public section

/-! # Simultaneous bit and win-count bounds from independent slopes -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch RankSlope

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Choose a field, place the grid and fill the spare positions once.
The same family works for all t and q, regardless of the strategy. -/
theorem greedyRankWideSlopeFamily : GreedyRankWideSlopeFamily V := by
  intro p b s k hs room
  obtain ⟨pp,hb,bp,sp,sk,gridSize,extra⟩ := room
  obtain ⟨prime,d,hprime,hd,card⟩ := (isPrimePow_nat_iff p).mp pp
  let _ : Fact (Nat.Prime prime) := ⟨hprime⟩
  let F := GaloisField prime d
  let _ : Fintype F := Fintype.ofFinite _
  let _ : LinearOrder F := LinearOrder.lift' (Fintype.equivFin F) (Fintype.equivFin F).injective
  have fp : Fintype.card F = p := (Nat.card_eq_fintype_card (α := F)).symm.trans
    ((GaloisField.card prime d hd.ne').trans card)
  obtain ⟨u⟩ : Nonempty (Fin b ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,fp]; exact bp)
  obtain ⟨slope⟩ : Nonempty (Fin s ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,fp]; exact sp)
  let D := Fin (Fintype.card V - p*b)
  let X := (F ×ₗ Fin b) ⊕ₗ D
  have count : Fintype.card X = Fintype.card V := by
    simp only [X,D,Fintype.card_lex,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,fp]
    omega
  let e := (monoEquivOfFin X count).symm.trans (monoEquivOfFin V rfl)
  let P := F → Equiv.Perm (Fin b)
  let r := chosen u e (Equiv.refl V) slope
  let pool := univ.image (fun a : Fin s × P => r a.1 a.2)
  have spare : k - s ≤ poolᶜ.card := by
    rcases extra with exactSize | enough
    · omega
    · have small : pool.card ≤ s * (Nat.factorial b)^p := by
        refine card_image_le.trans ?_
        simp only [P,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,
          Fintype.card_fin,fp,le_refl]
      rw [card_compl,Fintype.card_perm]
      omega
  obtain ⟨Z,free,sz⟩ := exists_subset_card_eq spare
  have outside (j : Fin s) (z : P) : r j z ∉ Z :=
    fun h => (mem_compl.mp (free h)) (mem_image.mpr ⟨(j,z),mem_univ _,rfl⟩)
  have rows : 2 ≤ Fintype.card (Fin b) := by rwa [Fintype.card_fin]
  obtain ⟨size,members,bits⟩ := greedyRankSlopeChosen u e (Equiv.refl V) slope rows Z outside
  obtain ⟨sep,key⟩ := chosen_properties u e (Equiv.refl V) slope rows
  have inj := (choicePopulation_properties r Z sep outside).1
  have pos : 0 < s * Fintype.card V :=
    Nat.mul_pos hs ((Nat.mul_pos (show 0 < p by omega) (show 0 < b by omega)).trans_le gridSize)
  refine ⟨univ.image (choicePopulation r Z),?_,?_,?_⟩
  · simpa only [Fintype.card_fin,fp] using size
  · intro A ha
    rw [members A ha,Fintype.card_fin,sz]
    omega
  · intro t q T paths
    refine ⟨bits t q T paths,?_⟩
    have wide := key.wide_count Z inj pos (by rw [Fintype.card_fin]) t q T
      (fun c => paths _ (mem_image_of_mem _ (mem_univ c)))
    simpa only [Nat.cast_mul] using wide

/-- Exact recovery requires enough win-count transcripts to encode
all members of the finite-field family. -/
theorem greedyRankWideSlope : GreedyRankWideSlope V := by
  intro p b s k t q hs room W all plan
  obtain ⟨T,paths,solve⟩ := plan
  obtain ⟨H,size,members,hard⟩ := greedyRankWideSlopeFamily p b s k hs room
  have bound := (hard t q T (fun A _ => paths (reply rankComparisonBit A))).2
  rw [filter_true_of_mem (fun A ha => solve A (all A (members A ha))),size,Nat.cast_pow] at bound
  exact bound

end RankingsWithoutFrequencies.Foundations.Choice
