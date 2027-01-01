module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakBoundaryStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartial
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Excluding the decreasing branch of the support bound

When every varying test isolates one private word, all but at most one
private word admit such tests. Remove t of them successively. If all the
private words on one side can be removed, the empty query in the last
cell forces one extra common word.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool} {t : ℕ} {A B : Finset X}

namespace SameWeakPatterns

private theorem one_small (h : SameWeakPatterns w (t+1) A B) (sep : Function.Injective w)
    (ht : 3 ≤ t) (many : t+3 ≤ (A ∆ B).card)
    (cap : A.card + B.card ≤ 2*((t+2)*(t+2)/2+1)) (i : I) :
    ∃ b : Bool, ((A ∆ B).filter fun x => w x i = b).card ≤ 1 := by
  by_contra! both
  have four (b : Bool) :
      4*t ≤ (A.filter fun x => w x i = b).card + (B.filter fun x => w x i = b).card := by
    have pos : 2 ≤ ((A.filter fun x => w x i = b) ∆ (B.filter fun x => w x i = b)).card := by
      rw [private_cell]
      exact both b
    have := (h.cell i b).two_mul_le_of_symmDiff sep pos
    have := (h.cell i b).symm.two_mul_le_of_symmDiff sep (by rw [symmDiff_comm]; exact pos)
    omega
  have large (b : Bool) := (h.cell i b).total_large sep (by omega : 2 ≤ t)
  have small (b : Bool) := (h.cell i b).total_small sep
    (by rw [private_cell]; exact Nat.lt_trans Nat.zero_lt_one (both b))
  simp only [private_cell] at large small
  have room : 2*((t+2)*(t+2)/2+1) < t*t + 2*t + 4*t := by
    by_cases eq : t = 3
    · subst t
      decide
    have half : 2*((t+2)*(t+2)/2+1) ≤ (t+2)*(t+2)+2 := by omega
    nlinarith only [half, show 4 ≤ t by omega]
  rw [← card_bit_partition w i (A ∆ B)] at many
  rw [← card_bit_partition w i A, ← card_bit_partition w i B] at cap
  by_cases hi : t ≤ ((A ∆ B).filter fun x => w x i = true).card
  · have := large true hi
    have := four false
    omega
  by_cases lo : t ≤ ((A ∆ B).filter fun x => w x i = false).card
  · have := large false lo
    have := four true
    omega
  nlinarith only [small true (lt_of_not_ge hi), small false (lt_of_not_ge lo),
    Nat.mul_le_mul_left (t+3) many, cap, room]

/-- Every word of the specified set is singled out by a single test
among the private words. -/
private def SingleTests (w : X → I → Bool) (M L : Finset X) : Prop :=
  ∀ x ∈ L, ∃ i, ∀ y ∈ M, w y i = w x i → y = x

private theorem except_one (sep : Function.Injective w) {M : Finset X}
    (pos : M.Nonempty) (few : ∀ i, ∃ b : Bool, (M.filter fun x => w x i = b).card ≤ 1) :
    ∃ x ∈ M, SingleTests w M (M.erase x) := by
  by_cases all : SingleTests w M M
  · obtain ⟨x, hx⟩ := pos
    exact ⟨x, hx, fun y hy => all y (mem_erase.mp hy).2⟩
  unfold SingleTests at all
  obtain ⟨x, bad⟩ := not_forall.mp all
  obtain ⟨hx, none⟩ := not_imp.mp bad
  refine ⟨x, hx, ?_⟩
  intro y hy
  obtain ⟨ne, ym⟩ := mem_erase.mp hy
  have choose : ∃ i, w y i ≠ w x i := by
    by_contra! eq
    exact ne (sep (funext eq))
  obtain ⟨i, hi⟩ := choose
  obtain ⟨b, hb⟩ := few i
  have iso (u : X) (hu : u ∈ M) (heq : w u i = b) :
      ∀ v ∈ M, w v i = w u i → v = u := by
    intro v hv e
    exact card_le_one_iff.mp hb (mem_filter.mpr ⟨hv, e.trans heq⟩) (mem_filter.mpr ⟨hu, heq⟩)
  have binary : ∀ a b c : Bool, a ≠ b → a = c ∨ b = c := by decide
  rcases binary _ _ b hi with eq | eq
  · exact ⟨i, iso y ym eq⟩
  · exact (none ⟨i, iso x hx eq⟩).elim

/-- With t private words isolated, the disjoint exceptional cells cost
at least t+(t−1)+⋯+1 shared words. If those t words exhaust the private
words of B, one further shared word is necessary. -/
private theorem peel_common (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (many : t < (A ∆ B).card) (L : Finset X) (sub : L ⊆ A ∆ B)
    (len : L.card = t) (units : SingleTests w (A ∆ B) L) (e : ℕ)
    (extra : e = 0 ∨ (e = 2 ∧ B \ A ⊆ L)) :
    t*(t+1)+e ≤ 2*(A ∩ B).card := by
  induction t generalizing A B L with
  | zero =>
    rcases extra with rfl | ⟨rfl, cover⟩
    · simp
    have small := card_le_card cover
    have sub' : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have ne := symmDiff_nonempty.mp (card_pos.mp many)
    rw [inter_eq_right.mpr sub']
    have := h.symm.card_gt sep ne.symm
    omega
  | succ t ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨i, hi⟩ := units x hx
    let b := w x i
    have different (y) (hy : y ∈ A ∆ B) : w y i = !b ↔ y ≠ x := by
      have flip : ∀ a b : Bool, a = (!b) ↔ a ≠ b := by decide
      rw [flip]
      exact ⟨fun ne eq => ne (congrArg (fun z => w z i) eq), fun ne eq => ne (hi y hy eq)⟩
    have keep : (A.filter fun y => w y i = !b) ∆ (B.filter fun y => w y i = !b) =
        (A ∆ B).erase x := by
      rw [private_cell]
      ext y
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hy, hy'⟩ => ⟨(different _ hy).mp hy', hy⟩,
        fun ⟨ne, hy⟩ => ⟨hy, (different _ hy).mpr ne⟩⟩
    have one : ((A.filter fun y => w y i = b) ∆ (B.filter fun y => w y i = b)).card = 1 := by
      rw [private_cell]
      refine card_eq_one_iff_existsUnique.mpr ⟨x, mem_filter.mpr ⟨sub hx, rfl⟩, ?_⟩
      exact fun y hy => hi y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    have first := (h.cell i b).overlap sep (symmDiff_nonempty.mp
      (card_pos.mp (by rw [one]; decide)))
    rw [one, ← filter_inter_distrib] at first
    have tail : t*(t+1)+e ≤ 2*((A ∩ B).filter fun y => w y i = !b).card := by
      rw [filter_inter_distrib]
      refine ih (h.cell i (!b)) ?_ (L.erase x) ?_ ?_ ?_ ?_
      · rw [keep, card_erase_of_mem (sub hx)]
        omega
      · rw [keep]
        exact erase_subset_erase x sub
      · rw [card_erase_of_mem hx, len]
        omega
      · rw [keep]
        intro y hy
        obtain ⟨j, hj⟩ := units y (mem_erase.mp hy).2
        exact ⟨j, fun z hz => hj z (mem_erase.mp hz).2⟩
      · rcases extra with h0 | ⟨h2, cover⟩
        · exact Or.inl h0
        refine Or.inr ⟨h2, ?_⟩
        intro y hy
        obtain ⟨yb, ya⟩ := mem_sdiff.mp hy
        obtain ⟨yb', bit⟩ := mem_filter.mp yb
        have hit := mem_sdiff.mpr ⟨yb', fun hya => ya (mem_filter.mpr ⟨hya, bit⟩)⟩
        exact mem_erase.mpr ⟨(different y (sub (cover hit))).mp bit, cover hit⟩
    have sum : ((A ∩ B).filter fun y => w y i = b).card +
        ((A ∩ B).filter fun y => w y i = !b).card = (A ∩ B).card := by
      have s := card_bit_partition w i (A ∩ B)
      cases b
      · exact (add_comm _ _).trans s
      · exact s
    nlinarith only [first, tail, sum]

/-- At equality in the common-part bound, every test has an answer
attained by at most one private word. -/
theorem endpoint_split (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 1 ≤ t) (tight : 2*((A ∆ B).card*(t+1)+1) =
      2*(A ∩ B).card + (A ∆ B).card*((A ∆ B).card+1)) (i : I) :
    ∃ b : Bool, ((A ∆ B).filter fun x => w x i = b).card ≤ 1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  by_contra! both
  have bound (b : Bool) := (h.cell i b).overlap sep
    (symmDiff_nonempty.mp (card_pos.mp (by rw [private_cell]; exact Nat.zero_lt_one.trans (both b))))
  simp only [private_cell, ← filter_inter_distrib] at bound
  rw [← card_bit_partition w i (A ∆ B), ← card_bit_partition w i (A ∩ B)] at tight
  nlinarith only [tight,bound true,bound false,
    Nat.mul_le_mul_right ((A ∆ B).filter fun x => w x i = false).card
      (show 2 ≤ _ from both true),
    Nat.mul_le_mul_left ((A ∆ B).filter fun x => w x i = true).card
      (show 2 ≤ _ from both false)]

private theorem endpoint_singleton (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (size : (A ∆ B).card = t+2) (common : 2*(A ∩ B).card = t*(t+1))
    {x : X} (hx : x ∈ A \ B)
    (singles : SingleTests w (A ∆ B) ((A ∆ B).erase x)) :
    (A \ B).card = 1 := by
  have pos := card_pos.mpr (show (A \ B).Nonempty from ⟨x,hx⟩)
  have count := private_card A B
  by_contra ne
  have incl : B \ A ⊆ (A ∆ B).erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_sdiff.mp hy).1),
      symmDiff_subset_sdiff' hy⟩
  have room : t ≤ ((A ∆ B).erase x).card := by
    rw [card_erase_of_mem (symmDiff_subset_sdiff hx)]
    omega
  obtain ⟨L,cover,sub,len⟩ := exists_subsuperset_card_eq incl (by omega) room
  have lower := peel_common h sep (by omega) L (sub.trans (erase_subset x _)) len
    (fun y hy => singles y (sub hy)) 2 (Or.inr ⟨rfl,cover⟩)
  omega

/-- If exactly t+2 words are private and the common-part bound is tight,
one population has just one private word. The test family can be infinite. -/
theorem endpoint_division (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 1 ≤ t) (size : (A ∆ B).card = t+2)
    (tight : 2*((A ∆ B).card*(t+1)+1) =
      2*(A ∩ B).card + (A ∆ B).card*((A ∆ B).card+1)) :
    (A \ B).card = 1 ∨ (B \ A).card = 1 := by
  obtain ⟨x,hx,singles⟩ := except_one sep (card_pos.mp (show 0 < (A ∆ B).card by omega))
    (h.endpoint_split sep ht tight)
  have common : 2*(A ∩ B).card = t*(t+1) := by
    rw [size] at tight
    nlinarith only [tight]
  rcases mem_symmDiff.mp hx with left | right
  · exact Or.inl (h.endpoint_singleton sep size common (mem_sdiff.mpr left) singles)
  rw [symmDiff_comm A B] at size singles
  rw [inter_comm A B] at common
  exact Or.inr (h.symm.endpoint_singleton sep size common (mem_sdiff.mpr right) singles)

private theorem large_common (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (many : t+2 ≤ (A ∆ B).card) (eq : A.card = B.card)
    (ht : 4 ≤ t) {x : X} (hx : x ∈ A \ B)
    (singles : SingleTests w (A ∆ B) ((A ∆ B).erase x)) :
    (t+1)*(t+1)+2 < A.card + B.card := by
  have room : t ≤ ((A ∆ B).erase x).card := by
    rw [card_erase_of_mem (symmDiff_subset_sdiff hx)]
    omega
  rw [total_card]
  by_cases few : (B \ A).card ≤ t
  · have incl : B \ A ⊆ (A ∆ B).erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_sdiff.mp hy).1),
        symmDiff_subset_sdiff' hy⟩
    obtain ⟨L, cover, sub, size⟩ := exists_subsuperset_card_eq incl few room
    have lb := peel_common h sep (by omega) L (sub.trans (erase_subset x _)) size
      (fun y hy => singles y (sub hy)) 2 (Or.inr ⟨rfl, cover⟩)
    nlinarith only [lb, many]
  · obtain ⟨L, sub, size⟩ := exists_subset_card_eq room
    have lb := peel_common h sep (by omega) L (sub.trans (erase_subset x _)) size
      (fun y hy => singles y (sub hy)) 0 (Or.inl rfl)
    have even := private_card A B
    rw [card_sdiff_comm eq] at even
    nlinarith only [lb, even, ht, lt_of_not_ge few]

/-- Throughout the exact error range the private count cannot lie on
the decreasing branch of the quadratic overlap inequality. -/
theorem private_le (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (eq : A.card = B.card) (range : WeakPatternErrorRange t A.card) :
    (A ∆ B).card ≤ t+1 := by
  by_contra! many
  rcases range.2 with ⟨ht, cap⟩ | ⟨rfl, cap⟩
  · cases t with
    | zero => omega
    | succ t =>
      change A.card ≤ (t+2)*(t+2)/2+1 at cap
      have few := one_small h sep (by omega) many (by omega)
      obtain ⟨x, hx, units⟩ := except_one sep
        (card_pos.mp (show 0 < (A ∆ B).card by omega)) few
      have big : (t+2)*(t+2)+2 < A.card + B.card := by
        rcases mem_symmDiff.mp hx with left | right
        · exact large_common h sep many eq ht (mem_sdiff.mpr left) units
        rw [symmDiff_comm A B] at many units
        rw [add_comm A.card B.card]
        exact large_common h.symm sep many eq.symm ht (mem_sdiff.mpr right) units
      omega
  · have := h.total_large sep (by decide) (by omega)
    omega

end SameWeakPatterns

/-- Every consistent estimate lies in the increasing branch of the
quadratic bound. A second missed word costs at least 4t−3 in support size. -/
theorem weakPatternBoundary : WeakPatternBoundary X I := by
  intro w sep t A B h eq range
  have lim := h.private_le sep eq range
  rw [SameWeakPatterns.private_card, card_sdiff_comm eq.symm] at lim
  have len : 2*(A \ B).card ≤ t+1 := by omega
  have cost : 2*(A \ B).card*(t+1)+1 ≤ A.card + 2*(A \ B).card*(A \ B).card := by
    by_cases same : A = B
    · subst B
      simpa using range.1
    exact weakPatternOverlap w sep t _ A B eq same rfl h
  refine ⟨⟨len, cost⟩, ?_⟩
  intro small
  by_contra! many
  have step : 2 + (A \ B).card ≤ t + 1 := by omega
  have d : (A \ B).card - 2 + 2 = (A \ B).card := Nat.sub_add_cancel many
  generalize (A \ B).card - 2 = u at d
  rw [← d] at cost step
  nlinarith only [cost, Nat.mul_le_mul_left u step, small]

end RankingsWithoutFrequencies.Foundations.Choice
