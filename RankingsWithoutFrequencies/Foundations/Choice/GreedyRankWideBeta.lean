module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideMerge
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRoundSimulation

@[expose] public section

/-! # Simulating grouped sorting at the explicit round budget -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

namespace WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V] {t k a d m : ℕ}

/-- A common list of m batches followed by d merge levels costs at
most m+2(n−1)d support extensions. -/
theorem merge_strategy (width : Admissible t k)
    (size : Fintype.card V ≤ a*2^d)
    (fit : Fintype.card V * (a-1) / 2 ≤ t*m) :
    Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t
      (roundCost t k * (m + 2 * (Fintype.card V-1) * d)) := by
  obtain ⟨L,len,T,ok⟩ := greedyRankWideMerge V a d size
  have count : L.card ⌈/⌉ t ≤ m := by
    apply (ceilDiv_le_iff_le_mul width.1).mpr
    exact le_trans (by omega : L.card ≤ Fintype.card V * (a-1) / 2) fit
  have plan := weakJoinSimulation rankComparisonBit t k ((Fintype.card V-1)*d) L T width ok
  exact relax plan (Nat.mul_le_mul_left _ (Nat.add_le_add count (by rw [Nat.mul_assoc])))

/-- A single all-name block with no merge recovers the population
using one orientation of every distinct pair. -/
theorem all_pairs_strategy (width : Admissible t k) :
    Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t
      (roundCost t k * ((Fintype.card V).choose 2 ⌈/⌉ t)) := by
  let n := Fintype.card V
  have fit : n*(n-1)/2 ≤ t*(n.choose 2 ⌈/⌉ t) := by
    rw [← Nat.choose_two_right]
    exact (ceilDiv_le_iff_le_mul width.1).mp le_rfl
  simpa only [Nat.mul_zero,Nat.add_zero] using
    merge_strategy (V := V) (a := n) (d := 0) width (by simp [n]) fit

/-- The number of levels obtained by doubling the size of sorted
blocks until the whole ground set fits. -/
theorem merge_levels (n : ℕ) (ha : 0 < a) :
    n ≤ a * 2 ^ Nat.clog 2 (n ⌈/⌉ a) :=
  (ceilDiv_le_iff_le_mul ha).mp (Nat.le_pow_clog Nat.one_lt_two _)

/-- Choosing groups of size k, up to twice the query width, uses
at most n initial support extensions. -/
theorem merge_size_strategy (width : Admissible t k) (hk : 0 < k) :
    Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t
      (roundCost t k * (Fintype.card V +
        2 * (Fintype.card V-1) * Nat.clog 2 (Fintype.card V ⌈/⌉ k))) := by
  refine merge_strategy width (merge_levels _ hk) ?_
  have len := Nat.mul_le_mul_left (Fintype.card V) ((Nat.sub_le k 1).trans width.2.1)
  rw [show Fintype.card V*(2*t) = 2*(t*Fintype.card V) by ring] at len
  omega

end WeakJoin

open WeakJoin

/-- With groups of size t, the common list fits in ⌈n/2⌉ batches.
Take the cheaper of this strategy and the all-pairs strategy. -/
theorem greedyRankWideBeta (V : Type*) [Fintype V] [LinearOrder V] :
    GreedyRankWideBeta V := by
  intro t k width
  unfold mergeRounds
  rcases min_choice ((Fintype.card V).choose 2 ⌈/⌉ t)
    ((Fintype.card V ⌈/⌉ 2) + 2 * (Fintype.card V-1) * Nat.clog 2 (Fintype.card V ⌈/⌉ t))
    with h | h <;> rw [h]
  · exact all_pairs_strategy width
  · refine merge_strategy width (merge_levels _ width.1) ?_
    have half : Fintype.card V ≤ 2 * (Fintype.card V ⌈/⌉ 2) :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).mp le_rfl
    have len := Nat.mul_le_mul half (Nat.sub_le t 1)
    rw [show 2*(Fintype.card V ⌈/⌉ 2)*t = 2*(t*(Fintype.card V ⌈/⌉ 2)) by ring] at len
    omega

end RankingsWithoutFrequencies.Foundations.Choice
