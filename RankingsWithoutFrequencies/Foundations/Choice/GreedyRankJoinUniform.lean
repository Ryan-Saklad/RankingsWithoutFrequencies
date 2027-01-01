module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSort
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallTrees
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Uniform recovery at the comparison widths for known size and known cap -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

variable {V : Type*}

variable [Fintype V] [LinearOrder V] {t k b d : ℕ}

/-- Increasing the stated budget preserves the same strategy. -/
theorem relax {X I O : Type*} {w : X → I → Bool} {W : Set (Finset X)}
    {good : Finset X → O → Prop} {m n : ℕ} (plan : Solves w W good t m) (le : m ≤ n) :
    Solves w W good t n := by
  obtain ⟨T, bound, ok⟩ := plan
  exact ⟨T, fun r => ⟨(bound r).1.trans le, (bound r).2⟩, ok⟩

/-- At any width, use blocks of size b and d merge levels for each
individual, extending the joint report one comparison at a time. -/
theorem sequential_merges (width : Admissible t k) (levels : Fintype.card V ≤ b*2^d) :
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t
      (1 + (k+1)*(Fintype.card V*b + k*(Fintype.card V*d))) := by
  obtain ⟨L, size, T, trees⟩ := greedyRankJoinSorter (V := V) b d levels
  exact relax (weakJoinSequential rankComparisonBit t k (Fintype.card V*d) L T width trees)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right size _)) _)

/-- Convert the large-width budget to the uniform formula. -/
theorem large_budget (n : ℕ) (pos : 0 < t) : sortBound n t ≤ uniformBound n t := by
  have order : n.choose 2 ⌈/⌉ t ≤ n*n ⌈/⌉ t := by
    rw [ceilDiv_le_iff_le_mul pos]
    exact (show n.choose 2 ≤ n*n by simpa [sq] using Nat.choose_le_pow n 2).trans
      ((ceilDiv_le_iff_le_mul pos).mp le_rfl)
  unfold sortBound uniformBound
  rw [Nat.mul_add n 1, Nat.mul_one]
  omega

/-- For t below 512, both the width and the population bound are
bounded by absolute constants. -/
theorem small_budget (width : Admissible t k) (small : t < 512) :
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (uniformBound (Fintype.card V) t) := by
  let n := Fintype.card V
  let levels := Nat.clog 2 (n ⌈/⌉ t)
  have pos := width.1
  have cap := width.2.1
  have factor : (k+1)*(2*t) ≤ 1048576 :=
    (Nat.mul_le_mul (show k+1 ≤ 1023 by omega)
      (show 2*t ≤ 1022 by omega)).trans (by decide)
  change Solves _ _ _ _ (14000 + 1048576 * min (n*n ⌈/⌉ t) (n * (1 + levels)))
  rcases min_choice (n*n ⌈/⌉ t) (n*(1+levels)) with h | h
  · rw [h]
    refine relax (sequential_merges (b := n) (d := 0) width (by simp [n])) ?_
    have cover : n*n ≤ t*(n*n ⌈/⌉ t) := (ceilDiv_le_iff_le_mul pos).mp le_rfl
    have cheap : (k+1)*(n*n) ≤ 1048576*(n*n ⌈/⌉ t) := calc
      _ ≤ (k+1)*(t*(n*n ⌈/⌉ t)) := Nat.mul_le_mul_left _ cover
      _ = ((k+1)*t)*(n*n ⌈/⌉ t) := (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (show t ≤ 2*t by omega)).trans factor)
    simp only [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add (by decide) cheap
  · rw [h]
    have len : n ≤ t*2^levels :=
      (ceilDiv_le_iff_le_mul pos).mp (Nat.le_pow_clog (by decide : 1 < 2) _)
    refine relax (sequential_merges width len) (Nat.add_le_add (by decide) ?_)
    calc
      (k+1)*(n*t + k*(n*levels)) ≤ (k+1)*(n*(2*t) + (2*t)*(n*levels)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_right _ cap))
      _ = ((k+1)*(2*t))*(n*(1+levels)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ factor

end WeakJoin

open WeakJoin

/-- All admissible widths use a common finite query bound. -/
theorem greedyRankJoinUniform {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankJoinUniform V := by
  intro t k width
  rcases lt_or_ge t 512 with small | large
  · exact small_budget width small
  · exact relax (greedyRankJoinSort t k large width.2.1) (large_budget _ width.1)

/-- Instantiate the bound both for the known-size width and for the
width determined by a cap on the population size. -/
theorem greedyRankJoinWidths {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankJoinWidths V := by
  intro k pos
  have known : Admissible (knownWidth k) k := by
    unfold Admissible knownWidth
    split <;> omega
  have upper : Admissible (capWidth k) k ∧ k ≤ capWidth k + 1 := by
    unfold Admissible capWidth
    split <;> omega
  constructor
  · obtain ⟨T, cost, ok⟩ := greedyRankJoinUniform (V := V) _ _ known
    exact ⟨T, cost, fun A ha => ok A ⟨(show A.card = k from ha).le, Or.inr ha⟩⟩
  · obtain ⟨T, cost, ok⟩ := greedyRankJoinUniform (V := V) _ _ upper.1
    exact ⟨T, cost, fun A ha => ok A ⟨ha, Or.inl upper.2⟩⟩

end RankingsWithoutFrequencies.Foundations.Choice
