module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBudget
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBatch
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The weak-query strategy at arbitrary sufficient widths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {C : ℝ}

namespace WeakJoin

/-- In the sparse regime choose b = ⌈n/k⌉ initial lists and take
the integral width per ranking and name, rounded up to at least one.
The same strategy works uniformly over the entire capped class. -/
theorem ParallelSort.sparse_strategy (sort : ParallelSort V C) (hc : 0 < C)
    {k t : ℕ} (hk : 1 ≤ k) (sparse : 40*k ≤ Fintype.card V) (cap : k ≤ t) :
    ∃ q : ℕ, Solves (rankComparisonBit (V := V)) {A | A.Nonempty ∧ A.card ≤ k}
      (fun A out => out = A) t q ∧
      (q : ℝ) ≤ wideUpperConstant C * wideLogScale (Fintype.card V) k t := by
  let n := Fintype.card V
  let b := n ⌈/⌉ k
  let y := wideAllowance n k t
  have kn : k ≤ n := by unfold n; omega
  have ht : 0 < t := by omega
  have cover : n ≤ b*k := by
    rw [Nat.mul_comm b]
    exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have size : 40 ≤ b := Nat.le_of_mul_le_mul_right (sparse.trans cover) hk
  obtain ⟨d,gaps,depth⟩ := sort.gap_depth hc hk kn (wideAllowance_pos n k t)
  exact ⟨_,greedyRankWideBatch V k b t y d hk kn size cover cap gaps,
    wideBatchBudget_le hk kn ht hc depth⟩

end WeakJoin

/-- The parallel-comparison estimate is needed only for sparse
populations at widths above k and below the all-pairs threshold. -/
theorem greedyRankWideUpper (hc : 0 < C) (sort : ParallelSort V C) :
    GreedyRankWideUpper V C := by
  intro k t hn hk width
  by_cases easy : t ≤ k ∨ Fintype.card V ≤ 40*k ∨ (Fintype.card V).choose 2 ≤ t
  · obtain ⟨q,plan,cost⟩ := greedyRankWideEasy (V := V) k t hn hk width easy
    have cmp : 1913 * 16 ≤ wideUpperConstant C := by unfold wideUpperConstant; linarith
    exact ⟨q,plan,cost.trans (mul_le_mul_of_nonneg_right cmp
      (zero_le_one.trans (wideLogScale_one_le _ _ _)))⟩
  obtain ⟨q,plan,cost⟩ := sort.sparse_strategy hc hk (t := t) (by omega) (by omega)
  exact ⟨q,plan.subset (fun _ h => ⟨h.1,h.2.1⟩),cost⟩

end RankingsWithoutFrequencies.Foundations.Choice
