module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapTailStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapThree
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthExamples
import Mathlib.Tactic

@[expose] public section

/-! # Interpolating a disjoint collision and small-width lower bounds -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical symmDiff

variable {X I : Type*} {w : X → I → Bool} [DecidableEq X] {A B : Finset X}
    {t m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]

namespace SameWeakPatterns

/-- Moving any selected private words of a disjoint collision to the
common part preserves agreement. -/
theorem interpolate (h : SameWeakPatterns w t A B) (dis : Disjoint A B)
    (fit : m ≤ A.card+B.card) :
    ∃ C D : Finset X, SameWeakPatterns w t C D ∧ (C ∆ D).card = m ∧
      (C ∩ D).card = A.card+B.card-m := by
  have len := card_union_of_disjoint dis
  obtain ⟨U,sub,num⟩ := exists_subset_card_eq
    (show A.card+B.card-m ≤ (A ∪ B).card by omega)
  have common : (A ∪ U) ∩ (B ∪ U) = U := by
    ext x
    simp only [mem_inter,mem_union]
    have no : x ∈ A → x ∈ B → False := fun a b => disjoint_left.mp dis a b
    tauto
  have all : (A ∪ U) ∆ (B ∪ U) = (A ∪ B) \ U := by
    ext x
    simp only [mem_symmDiff,mem_union,mem_sdiff]
    have no : x ∈ A → x ∈ B → False := fun a b => disjoint_left.mp dis a b
    tauto
  refine ⟨_,_,h.union_right U,?_,congrArg card common |>.trans num⟩
  rw [all,card_sdiff_of_subset sub]
  omega

/-- Fewer than 2^(t+1) private words in a nontrivial collision require
at least one common word. -/
theorem overlap_positive (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (pos : 0 < (A ∆ B).card) (few : (A ∆ B).card < 2^(t+1)) : 1 ≤ (A ∩ B).card := by
  have ne := symmDiff_nonempty.mp (card_pos.mp pos)
  by_contra! small
  have dis : Disjoint A B := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  have left := h.pow_le_of_disjoint sep dis ne
  have right := h.symm.pow_le_of_disjoint sep dis.symm ne.symm
  have := total_card A B
  rw [pow_succ] at few
  omega

private theorem cell_two (h : SameWeakPatterns w 2 A B) (sep : Function.Injective w)
    (i : I) (b : Bool) (pos : 1 ≤ ((A ∆ B).filter fun x => w x i = b).card) :
    let u := ((A ∆ B).filter fun x => w x i = b).card
    let c := ((A ∩ B).filter fun x => w x i = b).card
    (u ≤ 2 → 2 ≤ c) ∧ (u ≤ 3 → 1 ≤ c) := by
  have ne : A.filter (fun x => w x i = b) ≠ B.filter (fun x => w x i = b) := by
    apply symmDiff_nonempty.mp
    rw [private_cell]
    exact card_pos.mp pos
  have bd := (h.cell i b).overlap sep ne
  rw [private_cell,← filter_inter_distrib] at bd
  dsimp only
  generalize ((A ∆ B).filter fun x => w x i = b).card = u at pos bd ⊢
  constructor
  · intro small
    have choices : u = 1 ∨ u = 2 := by omega
    rcases choices with rfl | rfl <;> linarith only [bd]
  · intro small
    nlinarith only [bd,Nat.mul_le_mul_left u small]

/-- Five private words at width two force at least three common words.
Without a nonsingleton split, the isolated-word bound is stronger. -/
theorem five_at_two (h : SameWeakPatterns w 2 A B) (sep : Function.Injective w)
    (size : (A ∆ B).card = 5) : 3 ≤ (A ∩ B).card := by
  by_cases split : ∃ i, ∀ b : Bool, 2 ≤ ((A ∆ B).filter fun z => w z i = b).card
  · obtain ⟨i,both⟩ := split
    have a := both true
    have b := both false
    have l := h.cell_two sep i true (by omega)
    have r := h.cell_two sep i false (by omega)
    have := card_bit_partition w i (A ∆ B)
    have := card_bit_partition w i (A ∩ B)
    omega
  obtain ⟨J,sub,num,iso⟩ := many_isolated sep (A ∆ B) 4 size split
  obtain ⟨i,_⟩ := private_split sep (show 2 ≤ (A ∆ B).card by omega)
  let : Nonempty I := ⟨i⟩
  choose! f sing using iso
  have bound := h.isolated_count sep J num sub f sing
  rw [num] at bound
  omega

/-- Six private words at width two force at least two common words. -/
theorem six_at_two (h : SameWeakPatterns w 2 A B) (sep : Function.Injective w)
    (size : (A ∆ B).card = 6) : 2 ≤ (A ∩ B).card := by
  obtain ⟨i,both⟩ := private_split sep (show 2 ≤ (A ∆ B).card by omega)
  have l := h.cell_two sep i true (both true)
  have r := h.cell_two sep i false (both false)
  have := card_bit_partition w i (A ∆ B)
  have := card_bit_partition w i (A ∩ B)
  omega

end SameWeakPatterns

/-- Interpolation on the parity example yields any number of private
rankings up to 2^(t+1), with one common ranking per missing word. -/
theorem rankOverlapInterpolation (room : t+2 ≤ Fintype.card V) (fit : m ≤ 2^(t+1)) :
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A ∆ B).card = m ∧ (A ∩ B).card = 2^(t+1)-m := by
  obtain ⟨A,B,a,b,dis,_,h⟩ := (greedyRankFiniteWidthExamples t room).2.1
  have sum : A.card+B.card = 2^(t+1) := by rw [a,b,pow_succ,mul_two]
  rw [← sum] at fit ⊢
  exact SameWeakPatterns.interpolate h dis fit

/-- The least overlap at one fewer than 2^(t+1) private rankings. -/
theorem greedyRankWeakOverlapTail : GreedyRankWeakOverlapTail V := by
  intro t room
  have pos : 2 ≤ 2^(t+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^t := by positivity
    omega
  constructor
  · obtain ⟨A,B,h,sz,c⟩ := rankOverlapInterpolation room (Nat.sub_le (2^(t+1)) 1)
    exact ⟨A,B,h,sz,c.trans (by omega)⟩
  · rintro _ ⟨A,B,h,sz,rfl⟩
    exact SameWeakPatterns.overlap_positive h rankComparisonBit_injective (by omega) (by omega)

/-- At least four names suffice for both remaining exact overlaps
at width two. -/
theorem rankOverlapTwo (room : 4 ≤ Fintype.card V) :
    IsLeastRankOverlap V 2 5 3 ∧ IsLeastRankOverlap V 2 6 2 := by
  refine ⟨⟨rankOverlapInterpolation (t := 2) (m := 5) room (by decide),?_⟩,
    ⟨rankOverlapInterpolation (t := 2) (m := 6) room (by decide),?_⟩⟩
  · rintro _ ⟨A,B,h,sz,rfl⟩
    exact SameWeakPatterns.five_at_two h rankComparisonBit_injective sz
  · rintro _ ⟨A,B,h,sz,rfl⟩
    exact SameWeakPatterns.six_at_two h rankComparisonBit_injective sz

end RankingsWithoutFrequencies.Foundations.Choice
