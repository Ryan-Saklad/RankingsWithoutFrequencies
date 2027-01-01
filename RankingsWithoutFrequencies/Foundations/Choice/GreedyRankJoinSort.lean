module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoin
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinAdaptive
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSortDecode

/-! # Two explicit weak-comparison strategies for sorting populations -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Combine the shared-list sorter with the simultaneous simulation,
paying at most two batches for each subsequent individual comparison. -/
theorem greedyRankJoinMerged {t k d : ℕ} (ht : 512 ≤ t) (cap : k ≤ 2*t)
    (levels : Fintype.card V ≤ t*2^d) :
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t
      (14000 * max 1 (Fintype.card V) + 28000 * (Fintype.card V * d)) := by
  obtain ⟨L, size, T, tree⟩ := greedyRankJoinSorter (V := V) t d levels
  let n := Fintype.card V
  have len : L.card ≤ (n-1+1)*t := size.trans (Nat.mul_le_mul_right _ (by omega))
  have ans := greedyRankJoinAdaptive t k (n-1) (n*d) L T ht cap len tree
  rw [show n-1+1 = max 1 n by omega] at ans
  exact ans

/-- For small alphabets use one orientation of every unordered pair.
For larger alphabets use shared within-block comparisons and logarithmically
many merge levels. The strategy takes the better query bound. -/
theorem greedyRankJoinSort : GreedyRankJoinSort V := by
  intro t k ht cap
  have pos : 0 < t := by omega
  let n := Fintype.card V
  let blocks := (n.choose 2 ⌈/⌉ t)
  let levels := Nat.clog 2 (n ⌈/⌉ t)
  have all : n.choose 2 ≤ (blocks-1+1)*t := by
    rw [Nat.mul_comm, ← ceilDiv_le_iff_le_mul pos]
    change blocks ≤ _
    omega
  have merge : n ≤ t*2^levels :=
    (ceilDiv_le_iff_le_mul pos).mp (Nat.le_pow_clog (by decide : 1 < 2) _)
  unfold sortBound
  rcases min_choice (14000 * max 1 blocks) (14000 * max 1 n + 28000 * (n * levels)) with h | h
  · have plan := greedyRankJoinFixed (V := V) t k (blocks-1) ht cap all
    rw [show blocks-1+1 = max 1 blocks by omega] at plan
    rw [h]
    exact plan
  · rw [h]
    exact greedyRankJoinMerged ht cap merge

end RankingsWithoutFrequencies.Foundations.Choice
