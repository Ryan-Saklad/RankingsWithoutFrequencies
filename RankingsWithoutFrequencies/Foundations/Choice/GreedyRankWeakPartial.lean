module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartialStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

@[expose] public section

/-! # Total size of two supports with the same binary patterns

Counting both sides lets us combine unequal cells even when the two
original supports have the same size.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

variable {X I : Type*} {w : X → I → Bool} {t : ℕ}

namespace SameWeakPatterns

theorem card_bit_partition (w : X → I → Bool) (i : I) (A : Finset X) :
    (A.filter fun x => w x i = true).card + (A.filter fun x => w x i = false).card =
      A.card := by
  simpa using card_filter_add_card_filter_not (s := A) (fun x => w x i = true)

variable [DecidableEq X] {A B : Finset X}

/-- Counting the private words separately on each side. -/
theorem private_card (A B : Finset X) :
    (A ∆ B).card = (A \ B).card + (B \ A).card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1

theorem total_card (A B : Finset X) :
    A.card + B.card = 2 * (A ∩ B).card + (A ∆ B).card := by
  have a := card_sdiff_add_card_inter A B
  have b := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at b
  rw [private_card]
  omega

theorem private_cell (A B : Finset X) (w : X → I → Bool) (i : I) (b : Bool) :
    (A.filter fun x => w x i = b) ∆ (B.filter fun x => w x i = b) =
      (A ∆ B).filter fun x => w x i = b := by
  ext x
  simp only [mem_filter, mem_symmDiff]
  tauto

theorem private_split (sep : Function.Injective w) (many : 2 ≤ (A ∆ B).card) :
    ∃ i, ∀ b : Bool, 0 < ((A ∆ B).filter fun x => w x i = b).card := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp many
  have distinguish : ∃ i, w x i ≠ w y i := by
    by_contra! eq
    exact hxy (sep (funext eq))
  obtain ⟨i, hi⟩ := distinguish
  have binary : ∀ a b : Bool, a ≠ b → ∀ c : Bool, a = c ∨ b = c := by decide
  refine ⟨i, fun b => card_pos.mpr ?_⟩
  rcases binary _ _ hi b with eq | eq
  · exact ⟨x, mem_filter.mpr ⟨hx, eq⟩⟩
  · exact ⟨y, mem_filter.mpr ⟨hy, eq⟩⟩

/-- Two private words in total force each support to have at least 2t
members. This includes the case of nested supports. -/
theorem two_mul_le_of_symmDiff (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (many : 2 ≤ (A ∆ B).card) : 2*t ≤ A.card := by
  cases t with
  | zero => simp
  | succ t =>
    obtain ⟨i, hi⟩ := private_split sep many
    have bound (b : Bool) : t < (A.filter fun x => w x i = b).card := by
      apply (h.cell i b).card_gt sep
      apply symmDiff_nonempty.mp
      rw [private_cell]
      exact card_pos.mp (hi b)
    have := card_bit_partition w i A
    have := bound true
    have := bound false
    omega

/-- The overlap inequality expressed in terms of the total size. -/
theorem total_overlap (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (pos : 0 < (A ∆ B).card) :
    2 * ((A ∆ B).card * (t+1) + 1) ≤ A.card + B.card + (A ∆ B).card * (A ∆ B).card := by
  have ne := symmDiff_nonempty.mp (card_pos.mp pos)
  rw [total_card]
  nlinarith only [h.overlap sep ne]

private theorem strict_merge {m n L R t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (many : t+4 ≤ m+n)
    (left : 2*(m*(t+1)+1) ≤ L + m*m)
    (right : 2*(n*(t+1)+1) ≤ R + n*n)
    (left' : t+3 ≤ m → 2*(m*(t+1)+1) < L + m*m)
    (right' : t+3 ≤ n → 2*(n*(t+1)+1) < R + n*n) :
    2*((m+n)*(t+1+1)+1) < L + R + (m+n)*(m+n) := by
  by_cases a : m = 1
  · have big : t+3 ≤ n := by omega
    subst m
    nlinarith only [left, right' big]
  by_cases b : n = 1
  · have big : t+3 ≤ m := by omega
    subst n
    nlinarith only [left' big, right]
  have two : 2 ≤ m := by omega
  have two' : 2 ≤ n := by omega
  nlinarith only [left, right, Nat.mul_le_mul_right n two, Nat.mul_le_mul_left m two']

theorem total_strict (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (many : t + 3 ≤ (A ∆ B).card) :
    2 * ((A ∆ B).card * (t+1) + 1) < A.card + B.card + (A ∆ B).card * (A ∆ B).card := by
  induction t generalizing A B with
  | zero =>
    nlinarith only [Nat.mul_le_mul_right (A ∆ B).card many, many,
      Nat.zero_le A.card, Nat.zero_le B.card]
  | succ t ih =>
    obtain ⟨i, hi⟩ := private_split sep (show 2 ≤ (A ∆ B).card by omega)
    have bounds (b : Bool) := (h.cell i b).total_overlap sep
      (by rw [private_cell]; exact hi b)
    have strict (b : Bool) := ih (h.cell i b)
    simp only [private_cell] at bounds strict
    rw [← card_bit_partition w i (A ∆ B)] at many ⊢
    rw [← card_bit_partition w i A, ← card_bit_partition w i B, add_add_add_comm]
    exact strict_merge (hi true) (hi false) many (bounds true) (bounds false)
      (strict true) (strict false)

/-- Distinct supports at width t ≥ 2 cannot both have size t+1. -/
theorem total_basic (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 2 ≤ t) (pos : 0 < (A ∆ B).card) :
    2*t+3 ≤ A.card + B.card := by
  have ne := symmDiff_nonempty.mp (card_pos.mp pos)
  by_cases sub : A ⊆ B
  · have := card_lt_card (show A ⊂ B from ⟨sub, fun back => ne (Subset.antisymm sub back)⟩)
    have := h.card_gt sep ne
    omega
  · have := h.add_two_le sep ht sub
    have := h.symm.card_gt sep ne.symm
    omega

/-- The increasing part of the overlap inequality gives a linear bound
for each cell with fewer private words than the available tests. -/
theorem total_small (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (pos : 0 < (A ∆ B).card) (small : (A ∆ B).card < t) :
    2 + (t+3)*(A ∆ B).card ≤ A.card + B.card := by
  nlinarith only [h.total_overlap sep pos,
    Nat.mul_le_mul_right (A ∆ B).card (show (A ∆ B).card + 1 ≤ t from small)]

/-- A quadratic lower bound, also for unequal supports, when at least t
words occur in exactly one support. -/
theorem total_large (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 2 ≤ t) (many : t ≤ (A ∆ B).card) : t*t + 2*t ≤ A.card + B.card := by
  induction t generalizing A B with
  | zero => omega
  | succ t ih =>
    by_cases base : t = 1
    · subst t
      have := h.two_mul_le_of_symmDiff sep many
      have := h.symm.two_mul_le_of_symmDiff sep (by rw [symmDiff_comm]; exact many)
      omega
    have ht' : 2 ≤ t := by omega
    obtain ⟨i, hi⟩ := private_split sep (ht.trans many)
    have basic (b : Bool) := (h.cell i b).total_basic sep ht'
      (by rw [private_cell]; exact hi b)
    have large (b : Bool) := ih (h.cell i b) ht'
    have small (b : Bool) := (h.cell i b).total_small sep (by rw [private_cell]; exact hi b)
    simp only [private_cell] at large small
    rw [← card_bit_partition w i (A ∆ B)] at many
    rw [← card_bit_partition w i A, ← card_bit_partition w i B]
    by_cases p : t ≤ ((A ∆ B).filter fun x => w x i = true).card
    · nlinarith only [large true p, basic false]
    by_cases q : t ≤ ((A ∆ B).filter fun x => w x i = false).card
    · nlinarith only [basic true, large false q]
    nlinarith only [small true (lt_of_not_ge p), small false (lt_of_not_ge q),
      Nat.mul_le_mul_left (t+3) many]

end SameWeakPatterns

/-- The quadratic bound on the common part is strict beyond t+2 private words. -/
theorem weakPatternStrictOverlap [DecidableEq X] : WeakPatternStrictOverlap X I := by
  intro w sep t A B h many
  nlinarith only [h.total_strict sep many, SameWeakPatterns.total_card A B]

/-- A consistent estimate of a small support misses fewer than k/t objects. -/
theorem weakPatternPartial [DecidableEq X] : WeakPatternPartial X I := by
  intro w sep t A B h ht
  refine ⟨h.total_large sep ht, ?_⟩
  intro eq pos small
  by_cases same : A = B
  · subst B
    simpa using pos
  have below : (A ∆ B).card < t := by
    by_contra! many
    have := h.total_large sep ht many
    omega
  rw [SameWeakPatterns.private_card, card_sdiff_comm eq.symm] at below
  have rsmall : 2 * (A \ B).card ≤ t := by omega
  nlinarith only [weakPatternOverlap w sep t _ A B eq same rfl h,
    Nat.mul_le_mul_left (A \ B).card rsmall, Nat.zero_le (A \ B).card]

end RankingsWithoutFrequencies.Foundations.Choice
