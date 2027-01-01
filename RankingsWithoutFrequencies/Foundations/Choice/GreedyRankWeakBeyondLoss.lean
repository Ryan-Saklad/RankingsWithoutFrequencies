module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakBeyondLossStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExtra
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimax
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Populations forcing loss above the quadratic radius

The common rankings hide twice as many private rankings as the claimed
loss. Padding preserves this property, so the actual private half can
be chosen after seeing the estimate.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch

variable {V : Type*} [Fintype V] [LinearOrder V] {t k r first : ℕ}

/-- The radius reaches its largest permitted value by the end of the
quadratic range, irrespective of the number of available rankings. -/
theorem weakPatternRadius_at_max (hk : (t + 1) ^ 2 / 2 + 1 ≤ k) :
    weakPatternRadius t k = (t + 1) / 2 := by
  have hi := (weakPatternRadius_candidate (t := t) (show 1 ≤ k by omega)).1
  refine le_antisymm (by omega) (WeakPatternLossCandidate.le_radius ?_)
  let s := (t + 1) / 2
  have h : 2 * s = t + 1 ∨ 2 * s + 1 = t + 1 := by omega
  have quad : 2 * (2 * s * (t + 1)) ≤ (t + 1) ^ 2 + 2 * (2 * s * s) := by
    rcases h with h | h <;> rw [← h] <;> nlinarith
  change WeakPatternLossCandidate t k s
  exact ⟨by omega, by omega⟩

/-- If a common part hides twice the proposed loss, then every size
from the first population through the capacity limit admits a pair
exchanging that many rankings and forces that loss for every strategy. -/
theorem weakRankLossInterval_of_hidden {Z U : Finset (Equiv.Perm V)}
    (same : SameRankPatterns t (Z ∪ U) Z) (away : Disjoint Z U) (len : U.card = 2 * r)
    (step : (t + 1) / 2 + 1 = r) (size : Z.card + r = first)
    (start : (t + 1) ^ 2 / 2 + 1 ≤ first) : WeakRankLossInterval V t first r := by
  constructor
  · have cap := card_le_univ (Z ∪ U)
    rw [card_union_of_disjoint away, Fintype.card_perm] at cap
    omega
  intro k hk room
  obtain ⟨C, count, dis, hidden⟩ := SameWeakPatterns.pad_hidden same away len
    (size.trans_le hk) (by rwa [Fintype.card_perm])
  refine ⟨by rw [weakPatternRadius_at_max (start.trans hk), step], ?_,
    fun _ _ plan => hidden.hidden_loss dis count len plan⟩
  obtain ⟨A, B, h, a, b, common⟩ := hidden.hidden_partition dis (show r + r ≤ U.card by omega)
  have ca := card_sdiff_add_card_inter A B
  have cb := card_sdiff_add_card_inter B A
  rw [a, common] at ca
  rw [b, inter_comm, common] at cb
  exact ⟨A, B, h, by omega, by omega, a, b⟩

/-- At even width the first failure is immediately after the quadratic range. -/
theorem greedyRankWeakEvenLoss : GreedyRankWeakEvenLoss V := by
  intro t ht even room first
  obtain ⟨u, hu⟩ := even
  have count : 2 * (t + 1).choose 2 = t ^ 2 + t := by
    rw [Nat.two_mul_choose_two, Nat.add_sub_cancel]
    ring
  have next : first = (t + 1) ^ 2 / 2 + 2 := by
    have sq : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    omega
  constructor
  · intro k
    unfold WeakPatternErrorRange
    rw [← sq]
    omega
  obtain ⟨Z, U, z, ulen, away, same⟩ := weakHiddenRankTwoExtra t room
  exact weakRankLossInterval_of_hidden same away (by omega) (by omega) (by omega) (by omega)

/-- At odd width the pair and triple cover gives the obstruction from
two sizes after the extended interval. -/
theorem greedyRankWeakOddLoss : GreedyRankWeakOddLoss V := by
  intro t _ odd room K
  obtain ⟨u, hu⟩ := odd
  obtain ⟨Z, U, z, ulen, away, same⟩ := weakHiddenRankThreeExtra t room
  have count : (t + 1) ^ 2 = 2 * (t + 1).choose 2 + t + 1 := by
    rw [Nat.two_mul_choose_two, Nat.add_sub_cancel]
    ring
  exact weakRankLossInterval_of_hidden same away (by omega) (by omega) (by omega) (by omega)

end RankingsWithoutFrequencies.Foundations.Choice
