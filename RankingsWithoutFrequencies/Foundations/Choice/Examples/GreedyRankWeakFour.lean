module

public import RankingsWithoutFrequencies.Foundations.Choice.Examples.GreedyRankWeakFourStatement
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-! # A difference of one fifth invisible to width-two weak queries -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open Finset WeakBatch RankingsWithoutFrequencies.Foundations.Probability

namespace FourNames

/-- Each test rules out at most one of the three alternative rankings. -/
private theorem match_two (x : Equiv.Perm (Fin 4)) (r : Fin 3 → Equiv.Perm (Fin 4))
    (S : Finset (Fin 4 × Fin 4)) (hs : S.card ≤ 2)
    (one : ∀ i, ∃ j : Fin 3, ∀ k, k ≠ j → rankComparisonBit (r k) i = rankComparisonBit x i) :
    ∃ k, ∀ i ∈ S, rankComparisonBit (r k) i = rankComparisonBit x i := by
  choose b hb using one
  obtain ⟨k,_,free⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image b).card < (univ : Finset (Fin 3)).card by
      rw [card_univ,Fintype.card_fin]
      exact card_image_le.trans_lt (by omega))
  refine ⟨k,fun i hi => hb i k ?_⟩
  exact fun e => free (e.symm ▸ mem_image_of_mem b hi)

private theorem left_matches : ∀ i, ∃ j : Fin 3, ∀ k, k ≠ j →
    rankComparisonBit (![bacd,acbd,abdc] k) i = rankComparisonBit abcd i := by
  decide +kernel

private theorem right_matches : ∀ i, ∃ j : Fin 3, ∀ k, k ≠ j →
    rankComparisonBit (![badc,adbc,abcd] k) i = rankComparisonBit abdc i := by
  decide +kernel

/-- Any two comparisons miss a possible swap on each side. -/
theorem same : SameRankPatterns 2 left right := by
  intro S hs f
  constructor
  · rintro ⟨x,hx,hit⟩
    rcases mem_insert.mp hx with rfl|h
    · obtain ⟨k,hk⟩ := match_two abcd ![bacd,acbd,abdc] S hs left_matches
      have sub : ∀ k : Fin 3, ![bacd,acbd,abdc] k ∈ right := by decide +kernel
      exact ⟨_,sub k,fun i hi => (hk i hi).trans (hit i hi)⟩
    exact ⟨x,mem_insert_of_mem h,hit⟩
  · rintro ⟨x,hx,hit⟩
    rcases mem_insert.mp hx with rfl|h
    · obtain ⟨k,hk⟩ := match_two abdc ![badc,adbc,abcd] S hs right_matches
      have sub : ∀ k : Fin 3, ![badc,adbc,abcd] k ∈ left := by decide +kernel
      exact ⟨_,sub k,fun i hi => (hk i hi).trans (hit i hi)⟩
    exact ⟨x,mem_insert_of_mem h,hit⟩

theorem occurs : (fun _ => true) ∈ reply rankComparisonBit left chain := by
  refine ⟨abcd,mem_insert_self _ _,?_⟩
  unfold passes
  decide +kernel

theorem absent : (fun _ => true) ∉ reply rankComparisonBit right chain := by
  change ¬ ∃ x ∈ right, ∀ i ∈ chain, rankComparisonBit x i = true
  decide +kernel

open scoped Classical in
private theorem mass (P : Finset (Equiv.Perm (Fin 4))) (h : P.Nonempty) :
    (uniformPMFOfFinset P h).toOuterMeasure wins =
      ((P.filter fun r => rankComparisonBit r (1,0) = true ∧
        rankComparisonBit r (3,2) = true).card : ENNReal) / P.card := by
  rw [toOuterMeasure_uniformPMFOfFinset_apply h]
  congr 3
  exact Finset.filter_congr fun _ _ => Iff.rfl

end FourNames

open FourNames

/-- The two supports agree weakly at width two, disagree at width three,
and give the displayed unequal joint probabilities at width two. -/
theorem greedyRankWeakFour : GreedyRankWeakFour := by
  have l : left.card = 5 := by decide +kernel
  have r : right.card = 5 := by decide +kernel
  have a : (left.filter fun x => rankComparisonBit x (1,0) = true ∧
      rankComparisonBit x (3,2) = true).card = 2 := by decide +kernel
  have b : (right.filter fun x => rankComparisonBit x (1,0) = true ∧
      rankComparisonBit x (3,2) = true).card = 1 := by decide +kernel
  refine ⟨l,r,by decide +kernel,same,by decide,occurs,absent,
    card_pos.mp (by omega), card_pos.mp (by omega), ?_⟩
  rw [mass, mass, a, b, l, r]
  norm_num
  intro eq
  have h := congrArg ENNReal.toReal eq
  norm_num at h

end RankingsWithoutFrequencies.Foundations.Choice.Examples
