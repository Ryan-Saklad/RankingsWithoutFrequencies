module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostStrategy
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthEncoding
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideMerge
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinUniform
import Mathlib.Tactic

@[expose] public section

/-! # A query budget for minimax partial recovery of rankings -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {t k d : ℕ}

/-- A single merge block needs no continuation. Its comparison list
separates the rankings with at most one test per unordered pair. -/
theorem WeakJoin.most_comparisons (V : Type*) [Fintype V] [LinearOrder V] :
    let n := Fintype.card V
    ∃ L : Finset (V × V), 2*L.card ≤ n*(n-1) ∧
      Function.Injective (code rankComparisonBit L) := by
  obtain ⟨L,len,T,ok⟩ := greedyRankWideMerge V (Fintype.card V) 0 (by simp)
  have idn : Identifies rankComparisonBit Set.univ L T 0 := by
    intro x _
    simpa only [Nat.mul_zero] using ok x
  have mem (x : Equiv.Perm V) : x ∈ possible Set.univ :=
    ⟨{x}, Set.mem_univ _, mem_singleton_self _⟩
  exact ⟨L,len,fun x y => idn.injective (mem x) (mem y)⟩

private theorem rounds {n r : ℕ} (ht : 2 ≤ t) (bound : 2*r ≤ n*(n-1)) :
    r ⌈/⌉ (t ⌈/⌉ 8) ≤ 4*((n*n) ⌈/⌉ t) := by
  have pos : 0 < t ⌈/⌉ 8 := by rw [Nat.ceilDiv_eq_add_pred_div]; omega
  apply (ceilDiv_le_iff_le_mul pos).mpr
  have tb : t ≤ 8*(t ⌈/⌉ 8) := (ceilDiv_le_iff_le_mul (by decide : 0 < (8:ℕ))).mp le_rfl
  have nt : n*n ≤ t*((n*n) ⌈/⌉ t) :=
    (ceilDiv_le_iff_le_mul (show 0 < t by omega)).mp le_rfl
  nlinarith only [bound,Nat.mul_le_mul_left n (Nat.sub_le n 1),
    nt,Nat.mul_le_mul_right ((n*n) ⌈/⌉ t) tb]

private theorem necessary (ht : 2 ≤ t) (hk : 1 ≤ k) (size : 4*k ≤ t*t)
    (room : t+2 ≤ Fintype.card V)
    (plan : ∃ q, Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q) :
    weakPatternRadius t k ≤ d := by
  by_cases two : t = 2
  · subst t
    obtain ⟨le,fit⟩ := weakPatternRadius_candidate (t := 2) hk
    have one : weakPatternRadius 2 k ≤ 1 := by omega
    have sq := Nat.mul_le_mul_left (2*weakPatternRadius 2 k) one
    omega
  have range : WeakPatternErrorRange t k := by
    refine ⟨hk,?_⟩
    by_cases three : t=3
    · subst t; right; omega
    left
    refine ⟨by omega,?_⟩
    have aux : t*t ≤ (t+1)*(t+1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact (greedyRankWeakMinimax t k d room range).mp plan

/-- In the whole quadratic range the explicit strategy reaches the
minimum worst-case number of missed rankings, even among strategies
with no prescribed finite query budget. -/
theorem greedyRankWeakMostEight : GreedyRankWeakMostEight V := by
  dsimp only [GreedyRankWeakMostEight]
  intro t k d ht hk size
  let n := Fintype.card V
  have hit (goal : (if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d) :
      Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d)
        t (8*k*((n*n) ⌈/⌉ t)) := by
    obtain ⟨L,bound,sep⟩ := most_comparisons V
    refine relax (weakPatternMostTwo rankComparisonBit L t k d sep ht hk size ?_) ?_
    · by_cases room : n ≤ t+1
      · right
        intro x
        obtain ⟨S,le,_,cert⟩ := greedyRankConsecutive x
        exact ⟨S, le.trans (show n-1 ≤ t by omega), cert⟩
      · exact Or.inl (by simpa only [ite_eq_right room] using goal)
    · exact (Nat.mul_le_mul_left (2*k) (rounds ht bound)).trans_eq (by unfold n; ring)
  refine ⟨⟨?_,fun le => ⟨_,hit le⟩⟩,hit⟩
  intro plan
  split
  · exact Nat.zero_le _
  · exact necessary ht hk size (by omega) plan

/-- The same minimax loss is attained within 12k ceil(n²/t) queries. -/
theorem greedyRankWeakMost : GreedyRankWeakMost V := by
  dsimp only [GreedyRankWeakMost]
  intro t k d ht hk size
  obtain ⟨loss,hit⟩ := greedyRankWeakMostEight (V := V) t k d ht hk size
  exact ⟨loss, fun goal => relax (hit goal) (Nat.mul_le_mul_right _ (by omega))⟩

end RankingsWithoutFrequencies.Foundations.Choice
