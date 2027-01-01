module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakManyStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartial
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Minority splits for recovery under weak binary tests

Following the minority principle of Kushilevitz, Linial, Rabinovich and
Saks, *Witness sets for families of binary vectors*, Lemma 4, when both
cells contain many private words we recurse on one with at most half
the private words. Small cells are charged by the overlap inequality.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool} {t : ℕ} {A B : Finset X}

namespace SameWeakPatterns

private theorem small_common (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (pos : 0 < (A ∆ B).card) (small : (A ∆ B).card ≤ t) :
    2 + (t+1)*(A ∆ B).card ≤ 2*(A ∩ B).card ∧ 2*(t+1) ≤ 2*(A ∩ B).card := by
  have ov := h.overlap sep (symmDiff_nonempty.mp (card_pos.mp pos))
  have lin : 2 + (t+1)*(A ∆ B).card ≤ 2*(A ∩ B).card := by
    nlinarith only [ov, Nat.mul_le_mul_left (A ∆ B).card small]
  refine ⟨lin, ?_⟩
  by_cases one : (A ∆ B).card = 1
  · rw [one] at ov
    omega
  nlinarith only [lin, Nat.mul_le_mul_left (t+1) (show 2 ≤ (A ∆ B).card by omega)]

private theorem minority_merge {m n L R t d l : ℕ}
    (many : t+1 < m+n) (lt : m+n < 2^(l+1)) (dec : d+l = t+1)
    (left : m ≤ t → 2 + (t+1)*m ≤ L ∧ 2*(t+1) ≤ L)
    (right : n ≤ t → 2 + (t+1)*n ≤ R ∧ 2*(t+1) ≤ R)
    (left' : ∀ a b : ℕ, a+b = t → t < m → m < 2^(b+1) → (a+2)*(a+1) ≤ L)
    (right' : ∀ a b : ℕ, a+b = t → t < n → n < 2^(b+1) → (a+2)*(a+1) ≤ R) :
    (d+2)*(d+1) ≤ L + R := by
  cases l with
  | zero =>
    rw [pow_one] at lt
    omega
  | succ l =>
    have td : d ≤ t := by omega
    rcases le_or_gt m t with ml | mg <;> rcases le_or_gt n t with nl | ng
    · have f := Nat.mul_le_mul (Nat.add_le_add_right td 2) (Nat.add_le_add_right td 1)
      nlinarith only [f, (left ml).1, (right nl).1,
        Nat.mul_le_mul_left (t+1) (show t+2 ≤ m+n from many)]
    · cases d with
      | zero => have := (left ml).2; omega
      | succ d =>
        have ih := right' d (l+1) (by omega) ng (by omega)
        nlinarith only [ih, (left ml).2, td]
    · cases d with
      | zero => have := (right nl).2; omega
      | succ d =>
        have ih := left' d (l+1) (by omega) mg (by omega)
        nlinarith only [ih, (right nl).2, td]
    · rw [pow_succ] at lt
      by_cases half : m < 2^(l+1)
      · have := left' d l (by omega) mg half
        omega
      · have := right' d l (by omega) ng (by omega)
        omega

/-- With more than t private words and fewer than 2^(l+1), the common
part contains at least 1+⋯+(d+1) words for d+l = t. -/
theorem common_of_private_lt_pow (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (d l : ℕ) (dec : d+l = t) (many : t < (A ∆ B).card)
    (lt : (A ∆ B).card < 2^(l+1)) : (d+2)*(d+1) ≤ 2*(A ∩ B).card := by
  induction t generalizing d l A B with
  | zero =>
    obtain rfl : d = 0 := by omega
    obtain rfl : l = 0 := by omega
    rw [pow_one] at lt
    have ov := h.overlap sep (symmDiff_nonempty.mp (card_pos.mp many))
    rw [show (A ∆ B).card = 1 by omega] at ov
    omega
  | succ t ih =>
    obtain ⟨i, hi⟩ := private_split sep (show 2 ≤ (A ∆ B).card by omega)
    have small (b : Bool) := (h.cell i b).small_common sep (by rw [private_cell]; exact hi b)
    have big (b : Bool) := ih (h.cell i b)
    simp only [private_cell, ← filter_inter_distrib] at small big
    rw [← card_bit_partition w i (A ∆ B)] at many lt
    rw [← card_bit_partition w i (A ∩ B), mul_add 2]
    exact minority_merge many lt dec (small true) (small false) (big true) (big false)

end SameWeakPatterns

/-- The logarithmic lower bound on overlap for arbitrary separating
binary tests and supports of possibly different sizes. -/
theorem weakPatternMany : WeakPatternMany X I := by
  intro w sep t A B h many lt
  have hl := Nat.log_lt_of_lt_pow (by omega : (A ∆ B).card ≠ 0) lt
  let l := Nat.log 2 (A ∆ B).card
  have bound := h.common_of_private_lt_pow sep (t-l) l
    (Nat.sub_add_cancel (show l ≤ t from Nat.le_of_lt_succ hl)) many
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  rw [Nat.choose_two_right]
  change (t+2-l)*(t+2-l-1)/2 ≤ _
  have h1 : t+2-l = t-l+2 := by unfold l; omega
  have h2 : t+2-l-1 = t-l+1 := by omega
  rw [h2, h1]
  omega

end RankingsWithoutFrequencies.Foundations.Choice
