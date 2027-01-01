module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthExamples

@[expose] public section

/-! # Least sufficient comparison widths at every finite number of names

The uniform thresholds also occur in *Vȳaléuri: Recovering hidden rankings
from linked endpoint observations*, Theorem C, doi:10.5281/zenodo.25791820.
Their finite-name versions truncate both thresholds at the width of a
consecutive-comparisons query.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace WeakJoin

/-- The arithmetic condition for the equal-size collision bound. -/
theorem knownWidth_le_iff {k t : ℕ} :
    knownWidth k ≤ t ↔ k < 2*t ∨ (3 ≤ t ∧ k ≤ 2*t) := by
  unfold knownWidth
  split <;> omega

/-- The arithmetic condition for the capped-size collision bound. -/
theorem capWidth_le_iff {k t : ℕ} :
    capWidth k ≤ t ↔ k ≤ t ∨ (2 ≤ t ∧ k ≤ t+1) := by
  unfold capWidth
  split <;> omega

private theorem double_lt_pow {t : ℕ} (ht : 3 ≤ t) : 2*t < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    omega

/-- At positive sizes the uniform threshold is the larger of the bit
length of k and half of k rounded up. -/
theorem knownWidth_eq_max {k : ℕ} (hk : 1 ≤ k) :
    knownWidth k = max (Nat.log 2 k + 1) ((k+1)/2) := by
  apply eq_of_forall_ge_iff
  intro t
  rw [knownWidth_le_iff,max_le_iff,
      show Nat.log 2 k + 1 ≤ t ↔ Nat.log 2 k < t from Iff.rfl,
      Nat.log_lt_iff_lt_pow (by decide) (show k ≠ 0 by omega)]
  by_cases h : 3 ≤ t
  · have := double_lt_pow h
    omega
  · have e : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases e with rfl|rfl|rfl <;> simp <;> omega

/-- At positive sizes the uniform threshold under a cap is the larger
of the bit length of the cap and the cap minus one. -/
theorem capWidth_eq_max {k : ℕ} (hk : 1 ≤ k) :
    capWidth k = max (Nat.log 2 k + 1) (k-1) := by
  apply eq_of_forall_ge_iff
  intro t
  rw [capWidth_le_iff,max_le_iff,
      show Nat.log 2 k + 1 ≤ t ↔ Nat.log 2 k < t from Iff.rfl,
      Nat.log_lt_iff_lt_pow (by decide) (show k ≠ 0 by omega)]
  by_cases h : 3 ≤ t
  · have := double_lt_pow h
    omega
  · have e : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases e with rfl|rfl|rfl <;> simp <;> omega

end WeakJoin

open WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
/-- Testing a name against itself gives a fixed answer, so deleting all
such comparisons does not change indistinguishability at any width. -/
theorem sameRankPatterns_iff_distinct {t : ℕ} {A B : Finset (Equiv.Perm V)} :
    SameRankPatterns t A B ↔
      ∀ S : Finset (V × V), S.card ≤ t → (∀ i ∈ S, i.1 ≠ i.2) → ∀ f : V × V → Bool,
        (∃ x ∈ A, ∀ i ∈ S, rankComparisonBit x i = f i) ↔
        ∃ y ∈ B, ∀ i ∈ S, rankComparisonBit y i = f i := by
  refine ⟨fun h S hs _ => h S hs,?_⟩
  intro h S hs f
  let T := S.filter fun i => i.1 ≠ i.2
  have small : T.card ≤ t := (card_filter_le _ _).trans hs
  have proper : ∀ i ∈ T, i.1 ≠ i.2 := fun _ hi => (mem_filter.mp hi).2
  have step {C D : Finset (Equiv.Perm V)}
      (eq : ∀ g : V × V → Bool, (∃ x ∈ C, ∀ i ∈ T, rankComparisonBit x i = g i) ↔
        ∃ y ∈ D, ∀ i ∈ T, rankComparisonBit y i = g i)
      (a : ∃ x ∈ C, ∀ i ∈ S, rankComparisonBit x i = f i) :
      ∃ y ∈ D, ∀ i ∈ S, rankComparisonBit y i = f i := by
    obtain ⟨x,hx,fit⟩ := a
    obtain ⟨y,hy,same⟩ := (eq (rankComparisonBit x)).mp ⟨x,hx,fun _ _ => rfl⟩
    refine ⟨y,hy,fun i hi => ?_⟩
    rw [← fit i hi]
    by_cases hz : i.1 = i.2
    · simp [rankComparisonBit,hz]
    · exact same i (mem_filter.mpr ⟨hi,hz⟩)
  exact ⟨step (h T small proper),step (fun g => (h T small proper g).symm)⟩

/-- Exact widths for finite ranking supports, with support size known
and with a cap. The lower bounds apply to nonempty populations. -/
theorem greedyRankFiniteWidth : GreedyRankFiniteWidth V := by
  intro k t _ hk
  constructor
  · intro bound
    constructor
    · intro identify
      by_contra bad
      obtain ⟨narrow,small⟩ := lt_min_iff.mp (lt_of_not_ge bad)
      have room : t+2 ≤ Fintype.card V := by change t < Fintype.card V - 1 at small; omega
      obtain ⟨centres,parity,_⟩ := greedyRankFiniteWidthExamples (V := V) t room
      by_cases large : 2*t+1 ≤ k
      · obtain ⟨A,B,a,b,_,ne,same⟩ := centres k large bound
        exact ne (identify A B a b same)
      · have ex : (k = 2 ∧ t = 1) ∨ (k = 4 ∧ t = 2) := by
          unfold knownWidth at narrow
          split at narrow <;> omega
        have eq : 2^t = k := by rcases ex with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
        obtain ⟨A,B,a,b,_,ne,same⟩ := parity
        exact ne (identify A B (a.trans eq) (b.trans eq) same)
    · intro enough A B a b same
      rcases min_le_iff.mp enough with width | full
      · apply greedyRankWeak t A B (a.trans b.symm) same
        rw [a]
        exact knownWidth_le_iff.mp width
      · exact same.eq_of_card_le full
  · constructor
    · intro identify
      by_contra bad
      obtain ⟨narrow,small⟩ := lt_min_iff.mp (lt_of_not_ge bad)
      have room : t+2 ≤ Fintype.card V := by change t < Fintype.card V - 1 at small; omega
      obtain ⟨_,parity,nested⟩ := greedyRankFiniteWidthExamples (V := V) t room
      by_cases large : t+2 ≤ k
      · obtain ⟨A,B,a,b,sub,same⟩ := nested
        exact sub.2 (identify A B (card_pos.mp (by omega)) (card_pos.mp (by omega))
          (by omega) (by omega) same).ge
      · have ex : (k = 1 ∧ t = 0) ∨ (k = 2 ∧ t = 1) := by
          unfold capWidth at narrow
          split at narrow <;> omega
        have eq : 2^t = k := by rcases ex with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
        obtain ⟨A,B,a,b,_,ne,same⟩ := parity
        exact ne (identify A B (card_pos.mp (by omega)) (card_pos.mp (by omega))
          (by omega) (by omega) same)
    · intro enough A B _ _ a b same
      rcases min_le_iff.mp enough with width | full
      · by_contra ne
        have h : SameWeakPatterns rankComparisonBit t A B := same
        have lo := h.card_gt rankComparisonBit_injective ne
        have hi := h.symm.card_gt rankComparisonBit_injective (Ne.symm ne)
        have sz := capWidth_le_iff.mp width
        exact ne (greedyRankWeak t A B (by omega) same (Or.inl (by omega)))
      · exact same.eq_of_card_le full

end RankingsWithoutFrequencies.Foundations.Choice
