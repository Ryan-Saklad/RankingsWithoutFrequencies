module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostExtensionStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMost
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The finite query budget for arbitrary batch width -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {t k b : ℕ}

/-- With m = t−b−1 the prefix admissibility constraint reduces to the
population bound k ≤ binom(t−b,2)+2. -/
theorem WeakJoin.batch_admissible (m k : ℕ) (hm : 1 ≤ m) :
    k + 2*(m-1) + m.choose 2 ≤ m*(m+1+1) ↔ k ≤ (m+1).choose 2 + 2 := by
  have h := Nat.two_mul_choose_two m
  have e : m-1+1 = m := Nat.sub_add_cancel hm
  have id := congrArg (fun a => m*a) e
  rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right]
  change k + 2*(m-1) + m.choose 2 ≤ m*(m+1+1) ↔ k ≤ m + m.choose 2 + 2
  constructor <;> intro g <;> nlinarith only [id,e,h,g]

private theorem in_range (ht : 4 ≤ t) (hk : 1 ≤ k) (size : k ≤ (t-b).choose 2 + 2) :
    WeakPatternErrorRange t k := by
  refine ⟨hk,.inl ⟨ht,?_⟩⟩
  have bd := size.trans (Nat.add_le_add_right
    (Nat.choose_le_choose 2 (show t-b ≤ t+1 by omega)) _)
  have ident := Nat.two_mul_choose_two (t+1)
  rw [Nat.add_sub_cancel] at ident
  rw [Nat.mul_add (t+1) t 1,Nat.mul_one]
  omega

/-- An explicit finite cost for every positive batch width b ≤ t−2.
The number of rounds uses the actual number of unordered pairs. -/
theorem greedyRankWeakMostBatches : GreedyRankWeakMostBatches V := by
  dsimp only [GreedyRankWeakMostBatches]
  intro t b k d ht hb bt hk size
  let n := Fintype.card V
  have hit (goal : (if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d) :
      Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d)
        t ((k+(b+1)*(t-b-2))*(n.choose 2 ⌈/⌉ b)) := by
    obtain ⟨L,bound,sep⟩ := most_comparisons V
    have len : L.card ≤ b * (n.choose 2 ⌈/⌉ b) := by
      have num : 2*L.card ≤ 2*n.choose 2 := by rw [Nat.two_mul_choose_two]; exact bound
      exact (show L.card ≤ n.choose 2 by omega).trans
        ((ceilDiv_le_iff_le_mul hb).mp le_rfl)
    let m := t-b-1
    have me : m+1 = t-b := by unfold m; omega
    have hm : 1 ≤ m := by omega
    have fit : k+2*(m-1) + m.choose 2 ≤ m*(t-b+1) := by
      simpa only [me] using (batch_admissible m k hm).mpr (by rwa [me])
    refine most_with_parameters sep hk hm (by omega) (by omega) fit ?_ len ?_
    · rw [show t-b-2 = m-1 by omega]
      exact le_of_eq (by ring)
    by_cases room : n ≤ t+1
    · right
      intro x
      obtain ⟨S,le,_,cert⟩ := greedyRankConsecutive x
      exact ⟨S,le.trans (show n-1 ≤ t by omega),cert⟩
    · exact Or.inl (by simpa only [ite_eq_right room] using goal)
  refine ⟨⟨?_,fun le => ⟨_,hit le⟩⟩,hit⟩
  intro plan
  split
  · exact Nat.zero_le _
  exact (greedyRankWeakMinimax t k d (by omega) (in_range ht hk size)).mp plan

end RankingsWithoutFrequencies.Foundations.Choice
