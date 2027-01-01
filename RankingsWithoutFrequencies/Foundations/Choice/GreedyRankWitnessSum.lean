module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWitnessSumStatement
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A sum bound for witnesses of marked words

Splitting on a coordinate charges one test to every marked descendant.
If the two children have a and b marks, this saves (a−1)(b−1) against
the bound at the parent. Compare the witness-set argument of Kushilevitz,
Linial, Rabinovich and Saks, JCTA 73 (1996), pp. 378–379.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace WeakJoin

private theorem merge_mark_cost {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a.choose 2 + b.choose 2 + (a+b) ≤ (a+b).choose 2 + 1 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have A := Nat.two_mul_choose_two (x+1)
  have B := Nat.two_mul_choose_two (y+1)
  have C := Nat.two_mul_choose_two (x+1+(y+1))
  rw [Nat.add_sub_cancel] at A B
  rw [show x+1+(y+1)-1 = x+1+y by omega] at C
  nlinarith only [A,B,C,Nat.zero_le (x*y)]

end WeakJoin

variable {I α : Type*}

/-- Simultaneous witnesses meeting the total cost bound, for an arbitrary
alphabet. A split tests equality with one value of one coordinate. -/
theorem markedWitnessSum : MarkedWitnessSum I α := by
  intro W M sub live
  induction M using Finset.strongInductionOn generalizing W with
  | _ M ih =>
    by_cases one : M.card = 1
    · obtain ⟨R,cost,sep⟩ := WeakBatch.separate W
      refine ⟨fun _ => R,?_,fun x hx y hy => sep y hy x (sub hx)⟩
      have pos := card_pos.mpr (live.mono sub)
      rw [sum_const,smul_eq_mul,one,one_mul]
      omega
    have many := card_pos.mpr live
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < M.card by omega)
    obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    let p (x : I → α) := x i = a i
    let q (x : I → α) := ¬ p x
    have pa : p a := rfl
    have qb : q b := Ne.symm diff
    have L : M.filter p ⊂ M := filter_ssubset.mpr ⟨b,hb,qb⟩
    have R : M.filter q ⊂ M := filter_ssubset.mpr ⟨a,ha,fun h => h pa⟩
    have l : (M.filter p).Nonempty := ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩
    have r : (M.filter q).Nonempty := ⟨b,mem_filter.mpr ⟨hb,qb⟩⟩
    obtain ⟨f,lf,ls⟩ := ih _ L (W.filter p) (filter_subset_filter p sub) l
    obtain ⟨g,rg,rs⟩ := ih _ R (W.filter q) (filter_subset_filter q sub) r
    let pick (x : I → α) := if p x then f x else g x
    refine ⟨fun x => insert i (pick x),?_,?_⟩
    · have cost : (∑ x ∈ M, (insert i (pick x)).card) ≤
          (∑ x ∈ M, (pick x).card) + M.card := by
        simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using
          (sum_le_sum (s := M) fun x _ => card_insert_le i (pick x))
      have split : (∑ x ∈ M, (pick x).card) =
          (∑ x ∈ M.filter p, (f x).card) + ∑ x ∈ M.filter q, (g x).card := by
        rw [← sum_filter_add_sum_filter_not M p]
        apply congrArg₂ Nat.add
        · exact sum_congr rfl fun x hx => by simp only [pick, (mem_filter.mp hx).2, ↓reduceIte]
        · exact sum_congr rfl fun x hx => by
            have neg : ¬ p x := (mem_filter.mp hx).2
            simp only [pick, neg, ↓reduceIte]
      rw [split] at cost
      have m : (M.filter p).card + (M.filter q).card = M.card :=
        card_filter_add_card_filter_not p
      have h : (W.filter p).card + (W.filter q).card = W.card :=
        card_filter_add_card_filter_not p
      have merge := WeakJoin.merge_mark_cost (card_pos.mpr l) (card_pos.mpr r)
      rw [m] at merge
      change (∑ x ∈ M, (insert i (pick x)).card) + 1 ≤ W.card + M.card.choose 2
      omega
    · intro x hx y hy same
      have agree := same i (mem_insert_self _ _)
      by_cases px : p x
      · have py : p y := agree.trans px
        apply ls x (mem_filter.mpr ⟨hx,px⟩) y (mem_filter.mpr ⟨hy,py⟩)
        intro j hj
        exact same j (mem_insert_of_mem (by simpa only [pick,px,↓reduceIte] using hj))
      · have qy : q y := fun h => px (agree.symm.trans h)
        apply rs x (mem_filter.mpr ⟨hx,px⟩) y (mem_filter.mpr ⟨hy,qy⟩)
        intro j hj
        exact same j (mem_insert_of_mem (by simpa only [pick,px,↓reduceIte] using hj))

/-- The shortest of the constructed witnesses meets the isolation
threshold. All words are isolated relative to the full candidate family. -/
theorem weakPatternIsolation : WeakPatternIsolation I := by
  intro W M s sub live bound
  obtain ⟨R,cost,sep⟩ := markedWitnessSum W M sub live
  by_contra! none
  have lower (x) (hx : x ∈ M) : s+1 ≤ (R x).card := by
    by_contra! small
    exact none x hx ⟨R x,by omega,sep x hx⟩
  have total := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at total
  omega

end RankingsWithoutFrequencies.Foundations.Choice
