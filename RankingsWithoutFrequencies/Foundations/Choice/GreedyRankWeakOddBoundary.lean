module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOddBoundaryStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapThree
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact loss for larger supports at odd widths

A split with at least two private words on each side forces a large total
support. Without such a split, the weighted section count applies to any
t+2 of the private words singled out by individual tests. Equal support
sizes and odd width then exclude the decreasing branch of the quadratic.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped symmDiff

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool} {t : ℕ} {A B : Finset X}

namespace SameWeakPatterns

/-- A test distinguishing two private words yields two cells in which
the supports differ. Each contributes at least 2t+1 to the total. -/
theorem total_two_private (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 3 ≤ t) (many : 2 ≤ (A ∆ B).card) : 4*t+2 ≤ A.card + B.card := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨i, hi⟩ := private_split sep many
  have lower (b : Bool) := (h.cell i b).total_basic sep (by omega)
    (by rw [private_cell]; exact hi b)
  rw [← card_bit_partition w i A, ← card_bit_partition w i B]
  have := lower true
  have := lower false
  omega

/-- At width at least five, t+3 or more private objects force the total
population size strictly past twice the odd-width threshold. The two
populations need not have equal size, and this bound also holds for even t. -/
theorem total_many_private (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 5 ≤ t) (many : t+3 ≤ (A ∆ B).card) :
    (t+1)^2 + 2*((t-1) ⌈/⌉ 3) + 2 ≤ A.card + B.card := by
  by_cases split : ∃ i, ∀ b : Bool, 2 ≤ ((A ∆ B).filter fun x => w x i = b).card
  · obtain ⟨i, both⟩ := split
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have four (b : Bool) := (h.cell i b).total_two_private sep (by omega)
      (by rw [private_cell]; exact both b)
    have large (b : Bool) := (h.cell i b).total_large sep (by omega)
    have small (b : Bool) := (h.cell i b).total_small sep
      (by rw [private_cell]; exact lt_of_lt_of_le (by decide) (both b))
    simp only [private_cell] at large small
    have target : (s+1+1)^2 + 2*((s+1-1) ⌈/⌉ 3) + 2 ≤ s*s + 2*s + (4*s+2) := by
      rw [Nat.add_sub_cancel, Nat.ceilDiv_eq_add_pred_div, show (s+1+1)^2 = s*s+4*s+4 by ring]
      omega
    apply target.trans
    rw [← card_bit_partition w i (A ∆ B)] at many
    rw [← card_bit_partition w i A, ← card_bit_partition w i B]
    by_cases hi : s ≤ ((A ∆ B).filter fun x => w x i = true).card
    · have := large true hi
      have := four false
      omega
    by_cases lo : s ≤ ((A ∆ B).filter fun x => w x i = false).card
    · have := large false lo
      have := four true
      omega
    nlinarith only [small true (lt_of_not_ge hi), small false (lt_of_not_ge lo),
      Nat.mul_le_mul_left (s+3) many, Nat.zero_le s]
  obtain ⟨J, sub, num, iso⟩ := many_isolated sep (A ∆ B) ((A ∆ B).card-1) (by omega) split
  obtain ⟨L, inc, size⟩ := exists_subset_card_eq (show t+2 ≤ J.card by omega)
  obtain ⟨i, _⟩ := private_split sep (show 2 ≤ (A ∆ B).card by omega)
  let : Nonempty I := ⟨i⟩
  choose! f sing using iso
  have bound := h.isolated_count sep L size (inc.trans sub) f (fun x hx => sing x (inc hx))
  rw [size, Nat.add_sub_assoc (by decide : 1 ≤ 2)] at bound
  have ident : 2*(t+1).choose 2 + (t+1) = (t+1)^2 := by
    rw [Nat.two_mul_choose_two, Nat.add_sub_cancel]
    ring
  have bd : 6*(t+1).choose 2 + 2*t ≤ 6*(A ∩ B).card + 2 := by
    nlinarith only [bound, ident]
  rw [total_card, Nat.ceilDiv_eq_add_pred_div]
  omega

end SameWeakPatterns

/-- The quadratic radius bounds the replacements between any two
indistinguishable supports of the specified equal size. -/
theorem weakPatternOddBoundary : WeakPatternOddBoundary X I := by
  intro w sep t A B ht odd h eq hk cap
  have limit : 2*(A \ B).card ≤ t+1 := by
    by_contra! large
    have parity := Nat.odd_iff.mp odd
    have many : t+3 ≤ (A ∆ B).card := by
      rw [SameWeakPatterns.private_card, card_sdiff_comm eq.symm]
      omega
    have := h.total_many_private sep ht many
    omega
  have candidate : WeakPatternLossCandidate t A.card (A \ B).card := by
    refine ⟨limit, ?_⟩
    by_cases same : A = B
    · subst B
      simpa using hk
    exact weakPatternOverlap w sep t _ A B eq same rfl h
  refine ⟨candidate.le_radius, fun small => ?_⟩
  have range : WeakPatternErrorRange t A.card := by
    refine ⟨hk, Or.inl ⟨by omega, ?_⟩⟩
    have : 2*A.card ≤ (t+1)*(t+1)+2 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      nlinarith only [small, Nat.zero_le u, Nat.zero_le (u*u)]
    omega
  exact (weakPatternBoundary w sep t A B h eq range).2 small

/-- The lower bound allows arbitrary estimates. A consistent estimate
attains the radius when all comparison queries are available. -/
theorem greedyRankWeakOddMinimax {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakOddMinimax V := by
  intro t k d ht odd room hk cap
  constructor
  · rintro ⟨q, plan⟩
    let r := weakPatternRadius t k
    have cand : WeakPatternLossCandidate t k r := weakPatternRadius_candidate hk
    have space : k+r ≤ Fintype.card (Equiv.Perm V) := by
      rw [Fintype.card_perm]
      apply le_trans _ (Nat.factorial_le room)
      rw [Nat.factorial_succ (t+1), Nat.factorial_succ t]
      apply le_trans _ (Nat.mul_le_mul_left (t+2)
        (Nat.le_mul_of_pos_right (t+1) (Nat.factorial_pos t)))
      rw [show (t+2)*(t+1) = (t+1)^2 + (t+1) by ring]
      rw [Nat.ceilDiv_eq_add_pred_div] at cap
      have := cand.1
      omega
    obtain ⟨Z, U, len, away, count, same⟩ := weakHiddenRankUnits t (2*r) room cand.1
    have size : Z.card+r ≤ k := by nlinarith only [count, cand.2]
    obtain ⟨C, sz, dis, hidden⟩ := SameWeakPatterns.pad_hidden same away len size space
    exact hidden.hidden_loss dis sz len plan
  · intro budget
    apply solves_iff_consistency.mpr
    intro A ha
    refine ⟨A, fun B hb same => ⟨ha, ?_⟩⟩
    change A.card = k at ha
    change B.card = k at hb
    have loss := (weakPatternOddBoundary _ rankComparisonBit_injective t B A ht odd same.symm
      (hb.trans ha.symm) (hb.symm ▸ hk) (hb.symm ▸ cap)).1
    rw [hb] at loss
    exact loss.trans budget

end RankingsWithoutFrequencies.Foundations.Choice
