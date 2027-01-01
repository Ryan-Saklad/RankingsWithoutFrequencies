module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapWindow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Charging long gaps to distinct missed blocks -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList

open Finset WeakBatch
open scoped Classical

/-- Index of a block length chosen directly from the gap size g and the
number b of lists. This does not require knowing which row is longest. -/
def scale (b g : ℕ) : ℕ := Nat.log 2 (g / (2*b^3))

/-- The chosen block size fits into every long enough gap by the
pigeonhole argument, and controls its length within a factor of two. -/
theorem scale_bounds {b g : ℕ} (hb : 0 < b) (large : 2*b^3 ≤ g) :
    let m := 2 ^ scale b g * b^2
    2*b*m ≤ g ∧ g < 4*b*m := by
  let d := 2*b^3
  have hd : 0 < d := by unfold d; positivity
  have pos : 1 ≤ g / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [d] using large)
  have lo := (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self 2 (show g / d ≠ 0 by omega))
  have hi := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g/d))
  refine ⟨le_trans (le_of_eq ?_) lo, lt_of_lt_of_eq hi ?_⟩
  · unfold scale d
    ring
  · unfold scale d
    rw [pow_succ]
    ring

/-- A finite sequence of costs whose i-th cost times 2^i is at most N
has sum at most 2N. The argument stays in the natural numbers. -/
theorem dyadic_cost_sum {N : ℕ} {cost : ℕ → ℕ} (h : ∀ i, 2^i * cost i ≤ N)
    (d : ℕ) : (∑ i ∈ range d, cost i) ≤ 2*N := by
  induction d generalizing cost with
  | zero => simp
  | succ d ih =>
    have tail : ∀ i : ℕ, 2^i * (2 * cost (i+1)) ≤ N := fun i => by
      rw [← Nat.mul_assoc, ← pow_succ]
      exact h (i+1)
    have rest := ih tail
    rw [← mul_sum] at rest
    have start : cost 0 ≤ N := by simpa using h 0
    rw [sum_range_succ']
    omega

variable {V : Type*} [Fintype V] [LinearOrder V] {b m N : ℕ}
  {r : Equiv.Perm V} {P : Finset V}

/-- Distinct gaps receive distinct blocks since a block contains at
least one name. This holds for any subfamily of sufficiently long gaps. -/
theorem gap_count_le_unhit (f : V → Fin b) (hb : 0 < b) (hm : 0 < m)
    {H : Finset (Finset V)} (sub : H ⊆ pivotGaps r P)
    (large : ∀ G ∈ H, 2*b*m ≤ G.card) :
    H.card ≤ ((aligned f (code rankComparisonBit (tests f) r) m).filter
      (fun A => Disjoint A P)).card := by
  have find := fun (G : Finset V) (h : G ∈ H) => unhit_in_gap f (sub h) hb hm (large G h)
  choose! block mem live inside using find
  refine card_le_card_of_injOn block (fun G hg => mem G hg) ?_
  intro G hg H' hh eq
  by_contra ne
  obtain ⟨x, hx⟩ := live G hg
  have hx' : x ∈ block H' := eq ▸ hx
  exact disjoint_left.mp (pivotGaps_pairwise r P (sub hg) (sub hh) ne)
    (inside G hg hx) (inside H' hh hx')

/-- At scale i the square cost times 2^i is at most 16 times the missed
block count times the cube of the block length. -/
theorem scale_cost (f : V → Fin b) (hb : 0 < b) (i : ℕ)
    {H : Finset (Finset V)} (sub : H ⊆ pivotGaps r P)
    (large : ∀ G ∈ H, 2*b^3 ≤ G.card)
    (same : ∀ G ∈ H, scale b G.card = i) :
    let m := 2^i*b^2
    let X := ((aligned f (code rankComparisonBit (tests f) r) m).filter
      (fun A => Disjoint A P)).card
    2^i * (∑ G ∈ H, G.card ^ 2) ≤ 16 * (X * m^3) := by
  let m := 2^i*b^2
  have bounds : ∀ G ∈ H, 2*b*m ≤ G.card ∧ G.card < 4*b*m := by
    intro G hg
    have bound := scale_bounds hb (large G hg)
    rw [same G hg] at bound
    exact bound
  have total : (∑ G ∈ H, G.card ^ 2) ≤ H.card * (4*b*m)^2 := by
    apply (sum_le_sum (s := H) (g := fun _ => (4*b*m)^2)
      (fun G hg => Nat.pow_le_pow_left (bounds G hg).2.le 2)).trans_eq
    rw [sum_const, smul_eq_mul]
  have hm : 0 < m := by unfold m; positivity
  have count := gap_count_le_unhit f hb hm sub fun G hg => (bounds G hg).1
  refine (Nat.mul_le_mul_left (2^i) total).trans ?_
  refine le_trans (le_of_eq ?_)
    (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (m^3) count))
  unfold m
  ring

/-- With a common bound N on the missed count times the cube of block
length, every realization of the word has total squared large-gap cost
at most 32N. This uses no assumptions about how the pivots were chosen. -/
theorem gap_square_le (f : V → Fin b) (hb : 0 < b)
    (miss : ∀ i : ℕ, ((aligned f (code rankComparisonBit (tests f) r) (2^i*b^2)).filter
      (fun A => Disjoint A P)).card * (2^i*b^2)^3 ≤ N) :
    (∑ G ∈ pivotGaps r P with 2*b^3 ≤ G.card, G.card ^ 2) ≤ 32*N := by
  let H := (pivotGaps r P).filter fun G => 2*b^3 ≤ G.card
  let index := fun G : Finset V => scale b G.card
  let cost := fun i : ℕ => ∑ G ∈ H with index G = i, G.card^2
  have cap (i : ℕ) : 2^i * cost i ≤ 16*N := by
    have sub : H.filter (fun G => index G = i) ⊆ pivotGaps r P :=
      (filter_subset _ _).trans (filter_subset _ _)
    exact (scale_cost f hb i sub (fun _ hg => (mem_filter.mp (mem_filter.mp hg).1).2)
      (fun _ hg => (mem_filter.mp hg).2)).trans (Nat.mul_le_mul_left 16 (miss i))
  let d := H.sup index + 1
  have count : (∑ i ∈ range d, cost i) = ∑ G ∈ H, G.card ^ 2 :=
    sum_fiberwise_of_maps_to (g := index) (fun _ hg =>
      mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := index) hg))) _
  exact count.symm.trans_le ((dyadic_cost_sum cap d).trans_eq (by ring))

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList
