module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapThreeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakSectionCount
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A sharp overlap bound with three more private words than tests

A binary split with two private words on each side gives a stronger bound
by the ordinary overlap inequality on both cells. In its absence all but
at most one private word must have a test distinguishing it from all the
others. The weighted section bound then applies to the common words.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical symmDiff

variable {X I : Type*} {w : X → I → Bool}

namespace SameWeakPatterns

/-- Without a test dividing D into two nonsingleton parts, at least
|D|−1 words in D are each singled out by an individual test. -/
theorem many_isolated (sep : Function.Injective w) (D : Finset X)
    (n : ℕ) (size : D.card = n+1)
    (no : ¬ ∃ i, ∀ b : Bool, 2 ≤ (D.filter fun z => w z i = b).card) :
    ∃ J ⊆ D, J.card = n ∧ ∀ x ∈ J, ∃ i, ∀ z ∈ D, w z i = w x i → z = x := by
  let P := fun x => ∃ i, ∀ z ∈ D, w z i = w x i → z = x
  let E := D.filter P
  have few : (D \ E).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    apply sep
    funext i
    by_contra diff
    have many (z) (hz : z ∈ D \ E) (b) (eq : w z i = b) :
        2 ≤ (D.filter fun a => w a i = b).card := by
      obtain ⟨dz,nz⟩ := mem_sdiff.mp hz
      by_contra! small
      have one := card_le_one.mp (Nat.le_of_lt_succ small)
      apply nz
      refine mem_filter.mpr ⟨dz,i,?_⟩
      intro a ha same
      exact one a (mem_filter.mpr ⟨ha,same.trans eq⟩) z (mem_filter.mpr ⟨dz,eq⟩)
    have binary : ∀ a b : Bool, a ≠ b → ∀ c : Bool, a = c ∨ b = c := by decide
    exact no ⟨i,fun b => (binary _ _ diff b).elim (many x hx b) (many y hy b)⟩
  have sub : E ⊆ D := filter_subset _ _
  have count := card_sdiff_add_card_eq_card sub
  obtain ⟨J,hj,num⟩ := exists_subset_card_eq (show n ≤ E.card by omega)
  exact ⟨J,hj.trans sub,num,fun _ hx => (mem_filter.mp (hj hx)).2⟩

private theorem split_bound {u v c d t : ℕ} (ht : 3 ≤ t) (a : 2 ≤ u) (b : 2 ≤ v)
    (size : u+v = t+3)
    (left : 2*(u*t+1) ≤ 2*c + u*(u+1)) (right : 2*(v*t+1) ≤ 2*d + v*(v+1)) :
    (t+1).choose 2 + (t-2) ≤ c+d := by
  have prod : 2*u + 2*v ≤ u*v + 4 := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le b
    rw [hp,hq]
    nlinarith only [Nat.zero_le (p*q)]
  have ident := Nat.two_mul_choose_two (t+1)
  rw [Nat.add_sub_cancel] at ident
  have sq : (u+v)*(u+v) = (t+3)*(t+3) := by rw [size]
  have lin : (u+v)*t = (t+3)*t := by rw [size]
  have bd : (t+1).choose 2 + t ≤ c+d+2 := by
    nlinarith only [left,right,prod,size,sq,lin,ident]
  omega

variable [DecidableEq X] {A B : Finset X} {t : ℕ}

/-- In the split case the extra term can be taken to be t−2. -/
theorem split_overlap_three (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 3 ≤ t) (size : (A ∆ B).card = t+3)
    (i : I) (many : ∀ b : Bool, 2 ≤ ((A ∆ B).filter fun z => w z i = b).card) :
    (t+1).choose 2 + (t-2) ≤ (A ∩ B).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have bound (b : Bool) :
      2*(((A ∆ B).filter fun z => w z i = b).card*(k+1)+1) ≤
        2*((A ∩ B).filter fun z => w z i = b).card +
        ((A ∆ B).filter fun z => w z i = b).card *
          (((A ∆ B).filter fun z => w z i = b).card+1) := by
    rw [← private_cell,filter_inter_distrib]
    apply (h.cell i b).overlap sep
    apply symmDiff_nonempty.mp
    rw [private_cell]
    exact card_pos.mp (lt_of_lt_of_le (by decide) (many b))
  rw [← card_bit_partition w i (A ∩ B)]
  exact split_bound ht (many true) (many false) ((card_bit_partition w i _).trans size)
    (bound true) (bound false)

end SameWeakPatterns

/-- The minimum overlap bound for t+3 private words and arbitrary
separating binary tests. No equality of population sizes is required. -/
theorem weakPatternOverlapThree [DecidableEq X] : WeakPatternOverlapThree X I := by
  intro w sep t ht A B h size
  by_cases split : ∃ i, ∀ b : Bool, 2 ≤ ((A ∆ B).filter fun z => w z i = b).card
  · obtain ⟨i,many⟩ := split
    have strong := h.split_overlap_three sep ht size i many
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  obtain ⟨J,sub,num,iso⟩ := SameWeakPatterns.many_isolated sep (A ∆ B) (t+2) size split
  obtain ⟨i,_⟩ := SameWeakPatterns.private_split sep
    (show 2 ≤ (A ∆ B).card by omega)
  let : Nonempty I := ⟨i⟩
  choose! f sing using iso
  have bound := h.isolated_count sep J num sub f sing
  rw [num, Nat.add_sub_assoc (by decide : 1 ≤ 2)] at bound
  have ident := Nat.two_mul_choose_two (t+1)
  rw [Nat.add_sub_cancel] at ident
  have bd : 6*(t+1).choose 2 + 2*t ≤ 6*(A ∩ B).card + 2 := by
    nlinarith only [bound,ident]
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

end RankingsWithoutFrequencies.Foundations.Choice
