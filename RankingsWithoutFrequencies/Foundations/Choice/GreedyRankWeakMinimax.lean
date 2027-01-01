module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimaxStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakBoundary
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakHidden
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteStrategy
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Exact worst-case loss for deterministic queries without frequencies

The lower bound works against inconsistent guesses as well. If the guess
omits r hidden words, include those words. Otherwise exclude r hidden
words it contains. In the latter case the guess has at least r false
positives and therefore at least r false negatives.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool}
    {t k q d r : ℕ} {Z U : Finset X}

theorem WeakPatternLossCandidate.le_radius (h : WeakPatternLossCandidate t k r) :
    r ≤ weakPatternRadius t k := by
  classical
  unfold weakPatternRadius
  exact Nat.le_findGreatest (by have := h.1; omega) h

theorem weakPatternRadius_candidate (hk : 1 ≤ k) :
    WeakPatternLossCandidate t k (weakPatternRadius t k) := by
  classical
  unfold weakPatternRadius
  exact Nat.findGreatest_spec (Nat.zero_le _) (by simp [WeakPatternLossCandidate, hk])

/-- An arbitrary strategy with loss at most d must tolerate the replacement
of r hidden words whenever all r-subsets of 2r hidden words are possible. -/
theorem SameWeakPatterns.hidden_loss (h : SameWeakPatterns w t (Z ∪ U) Z)
    (away : Disjoint Z U) (size : Z.card+r = k) (len : U.card = 2*r)
    (plan : Solves w {A | A.card = k} (fun A (E : Finset X) => E.card = k ∧ (A \ E).card ≤ d) t q) :
    r ≤ d := by
  obtain ⟨E, ok⟩ := plan.consistency Z
  have valid (P : Finset X) (sub : P ⊆ U) (sz : P.card = r) :
      E.card = (Z ∪ P).card ∧ ((Z ∪ P) \ E).card ≤ d := by
    have full : (Z ∪ P).card = k := by rw [card_union_of_disjoint (away.mono_right sub), sz, size]
    have same := h.hidden_subsets (C := Z) Subset.rfl (empty_subset U) sub
    rw [union_empty] at same
    have good := ok (Z ∪ P) full same
    exact ⟨good.1.trans full.symm, good.2⟩
  by_cases out : r ≤ (U \ E).card
  · obtain ⟨P, sub, sz⟩ := exists_subset_card_eq out
    have missed : P ⊆ (Z ∪ P) \ E :=
      subset_sdiff.mpr ⟨subset_union_right, (subset_sdiff.mp sub).2⟩
    exact sz.ge.trans ((card_le_card missed).trans (valid P (sub.trans sdiff_subset) sz).2)
  · have total := card_sdiff_add_card_inter U E
    obtain ⟨Q, sub, sz⟩ := exists_subset_card_eq (show r ≤ (U ∩ E).card by omega)
    have uq : Q ⊆ U := sub.trans inter_subset_left
    have n : (U \ Q).card = r := by rw [card_sdiff_of_subset uq]; omega
    obtain ⟨equal, bound⟩ := valid (U \ Q) sdiff_subset n
    have falsePos : Q ⊆ E \ (Z ∪ U \ Q) := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp (sub hx)).2, ?_⟩
      intro hmem
      rcases mem_union.mp hmem with hz | hu
      · exact disjoint_left.mp away hz (uq hx)
      · exact (mem_sdiff.mp hu).2 hx
    rw [← card_sdiff_comm equal] at bound
    exact sz.ge.trans ((card_le_card falsePos).trans bound)

/-- Padding the common part to total support size k preserves all choices
of r hidden words. -/
theorem SameWeakPatterns.pad_hidden [Fintype X] (h : SameWeakPatterns w t (Z ∪ U) Z)
    (away : Disjoint Z U) (len : U.card = 2*r) (size : Z.card+r ≤ k)
    (room : k+r ≤ Fintype.card X) :
    ∃ C : Finset X, C.card+r = k ∧ Disjoint C U ∧ SameWeakPatterns w t (C ∪ U) C := by
  have incl : Z ⊆ univ \ U := subset_sdiff.mpr ⟨subset_univ _, away⟩
  have capacity : k-r ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨C, cover, sub, sz⟩ := exists_subsuperset_card_eq incl (by omega) capacity
  have same := h.hidden_subsets cover (Subset.rfl : U ⊆ U) (empty_subset U)
  rw [union_empty] at same
  exact ⟨C, by omega, (subset_sdiff.mp sub).2, same⟩

/-- A consistent estimate attains the quadratic radius on any finite
collection of separating binary tests. -/
theorem weakPatternRadius_upper [Finite I] (sep : Function.Injective w)
    (range : WeakPatternErrorRange t k) (budget : weakPatternRadius t k ≤ d) :
    ∃ q, Solves w {A | A.card = k} (fun A (E : Finset X) => E.card = k ∧ (A \ E).card ≤ d) t q := by
  apply solves_iff_consistency.mpr
  intro A ha
  refine ⟨A, fun B hb same => ⟨ha, ?_⟩⟩
  change A.card = k at ha
  change B.card = k at hb
  have candidate := (weakPatternBoundary w sep t B A same.symm
    (hb.trans ha.symm) (hb.symm ▸ range)).1
  rw [hb] at candidate
  exact candidate.le_radius.trans budget

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem factorial_room (room : t+2 ≤ Fintype.card V)
    (range : WeakPatternErrorRange t k) (few : 2*r ≤ t+1) :
    k+r ≤ Fintype.card (Equiv.Perm V) := by
  rw [Fintype.card_perm]
  apply le_trans _ (Nat.factorial_le room)
  have limit : k ≤ (t+1)*(t+1)/2+1 := by
    rcases range.2 with h | ⟨rfl, h⟩
    · exact h.2
    · omega
  have coarse : k+r ≤ (t+1)*(t+1)+(t+1) := by
    have time : 3 ≤ t := by rcases range.2 with h | h <;> omega
    omega
  rw [Nat.factorial_succ (t+1), Nat.factorial_succ t]
  have big := Nat.mul_le_mul_left (t+2)
    (Nat.le_mul_of_pos_right (t+1) (Nat.factorial_pos t))
  nlinarith only [coarse, big]

/-- Every candidate r forces loss at least r, with no consistency
requirement on estimates and no restriction on the finite query budget. -/
theorem weakHiddenRankLoss (room : t+2 ≤ Fintype.card V)
    (range : WeakPatternErrorRange t k) (candidate : WeakPatternLossCandidate t k r)
    (plan : Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q) : r ≤ d := by
  obtain ⟨Z,U,len,away,count,h⟩ := weakHiddenRankUnits t (2*r) room candidate.1
  have size : Z.card+r ≤ k := by nlinarith only [count, candidate.2]
  obtain ⟨C,sz,dis,same⟩ := SameWeakPatterns.pad_hidden h away len size
    (factorial_room room range candidate.1)
  exact same.hidden_loss dis sz len plan

/-- The quadratic radius is the exact deterministic minimax loss. -/
theorem greedyRankWeakMinimax : GreedyRankWeakMinimax V := by
  intro t k d room range
  constructor
  · rintro ⟨_,plan⟩
    exact weakHiddenRankLoss room range (weakPatternRadius_candidate range.1) plan
  · exact weakPatternRadius_upper rankComparisonBit_injective range

/-- The one-replacement range is sharp for each width t ≥ 3. -/
theorem greedyRankWeakCutoff : GreedyRankWeakCutoff V := by
  intro t ht room
  by_cases three : t = 3
  · subst t
    obtain ⟨A,B,a,b,dis,_,h⟩ := (greedyRankFiniteWidthExamples 3 room).2.1
    exact ⟨A,B,h,a.trans b.symm,by simp [dis,a]⟩
  · obtain ⟨A,B,h,eq,count,cost⟩ := (greedyRankWeakHidden t room).2 2 (by decide) (by omega)
    exact ⟨A,B,h,eq,by rw [ite_eq_right three]; exact ⟨by omega, count⟩⟩

/-- For two disjoint populations of size eight the rankings guessed
correctly in the first population are false positives in the second. -/
theorem greedyRankWeakEightLoss : GreedyRankWeakEightLoss V := by
  constructor
  · have lo : 1 ≤ weakPatternRadius 3 8 :=
      WeakPatternLossCandidate.le_radius (by constructor <;> decide)
    obtain ⟨hi, cost⟩ := weakPatternRadius_candidate (t := 3) (k := 8) (by decide)
    by_contra ne
    have two : weakPatternRadius 3 8 = 2 := by omega
    rw [two] at cost
    omega
  intro room
  obtain ⟨A, B, same, eq, facts⟩ := greedyRankWeakCutoff (V := V) 3 (by decide) room
  rw [ite_eq_left rfl] at facts
  obtain ⟨ha, dis⟩ := facts
  have hb := eq.symm.trans ha
  have loss (E : Finset (Equiv.Perm V)) (he : E.card = 8) :
      4 ≤ (A \ E).card ∨ 4 ≤ (B \ E).card := by
    have sub : A ∩ E ⊆ E \ B :=
      subset_sdiff.mpr ⟨inter_subset_right, dis.mono_left inter_subset_left⟩
    have hit := card_le_card sub
    rw [card_sdiff_comm (he.trans hb.symm)] at hit
    have := card_sdiff_add_card_inter A E
    omega
  refine ⟨⟨A, B, same, ha, hb, dis, loss⟩, ?_⟩
  intro q d plan
  obtain ⟨E, good⟩ := plan.consistency A
  have left := good A ha (fun _ _ _ => Iff.rfl)
  have right := good B hb same
  exact (loss E left.1).elim (fun h => h.trans left.2) (fun h => h.trans right.2)

end RankingsWithoutFrequencies.Foundations.Choice
