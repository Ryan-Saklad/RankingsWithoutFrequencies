module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRandomCostStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Averaging deterministic success counts over a random seed

The finite-family argument of Yao's minimax principle uses only the
measurability of the success events for the finitely many inputs.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset MeasureTheory RankingsWithoutFrequencies.Foundations.Sequence
open scoped ENNReal Classical

namespace WeakBatch

variable {S X I : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {w : X → I → Bool} {W : Set (Finset X)} {t q : ℕ}

/-- Any upper bound on the count of successful inputs of every fixed
tree gives a lower bound on the worst-case randomized error. -/
theorem RandomRecovery.count [DecidableEq X] (plan : RandomRecovery μ w W t q) (H : Finset (Finset X))
    (inside : ∀ A ∈ H, A ∈ W) (c : ℕ)
    (limit : ∀ T : QueryTree (Finset I) (Set (I → Bool)) (Finset X),
      (∀ A ∈ H, T.depth (reply w A) ≤ q ∧ ∀ J ∈ T.queries (reply w A), J.card ≤ t) →
      (H.filter fun A => T.run (reply w A) = A).card ≤ c) :
    2*H.card ≤ 3*c := by
  obtain ⟨T, ok⟩ := plan
  let hit (A : Finset X) := {s | (T s).run (reply w A) = A}
  have meas (A) (ha : A ∈ H) : MeasurableSet (hit A) := (ok A (inside A ha)).2.1
  have point (s : S) : ∑ A ∈ H, (hit A).indicator (1 : S → ℝ≥0∞) s ≤ c := by
    have bound := limit (T s) (fun A ha => (ok A (inside A ha)).1 s)
    simpa only [hit, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, sum_boole]
      using (Nat.cast_le (α := ℝ≥0∞)).mpr bound
  have expected : ∑ A ∈ H, μ (hit A) ≤ c := by
    calc
      _ = ∑ A ∈ H, ∫⁻ s, (hit A).indicator 1 s ∂μ :=
        sum_congr rfl fun A ha => (lintegral_indicator_one (meas A ha)).symm
      _ = ∫⁻ s, ∑ A ∈ H, (hit A).indicator 1 s ∂μ :=
        (lintegral_finsetSum H (f := fun A => (hit A).indicator (1 : S → ℝ≥0∞))
          (fun A ha => measurable_one.indicator (meas A ha))).symm
      _ ≤ ∫⁻ _s, (c : ℝ≥0∞) ∂μ := lintegral_mono point
      _ = _ := by simp
  have lower : (2 : ℝ≥0∞) * H.card ≤ 3*c := by
    calc
      _ = ∑ _A ∈ H, (2 : ℝ≥0∞) := by simp [mul_comm]
      _ ≤ ∑ A ∈ H, 3 * μ (hit A) := sum_le_sum fun A ha => (ok A (inside A ha)).2.2
      _ = 3 * ∑ A ∈ H, μ (hit A) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_right expected 3
  exact_mod_cast lower

/-- Two thirds success cannot be attained with no queries when there
are two possible populations. -/
theorem RandomRecovery.positive [Fintype X] {k : ℕ} (plan : RandomRecovery μ w W t q)
    (all : ∀ A, A.card = k → A ∈ W) (pos : 1 ≤ k) (room : k < Fintype.card X) :
    1 ≤ q := by
  by_contra! zero
  let H := (univ : Finset X).powersetCard k
  have many : 2 ≤ H.card := by
    unfold H
    rw [card_powersetCard, card_univ]
    apply le_trans _ (Nat.choose_le_choose k (show k+1 ≤ Fintype.card X from room))
    rw [Nat.choose_succ_self_right]
    omega
  have few : 2*H.card ≤ 3*1 := by
    refine plan.count H (fun A ha => all A (mem_powersetCard.mp ha).2) 1 ?_
    intro T paths
    apply card_le_one_iff.mpr
    intro A B ha hb
    obtain ⟨a,sa⟩ := mem_filter.mp ha
    have sb := (mem_filter.mp hb).2
    have budget := (paths A a).1
    rw [QueryTree.depth] at budget
    have none := List.length_eq_zero_iff.mp
      (show (T.queries (reply w A)).length = 0 by omega)
    exact sa.symm.trans ((T.run_congr (reply w A) (reply w B) (by simp [none])).trans sb)
  omega

/-- The slope family transfers with a two-thirds multiplier on its
cardinality and no change to the deterministic transcript count. -/
theorem RandomRecovery.slope_count {V : Type*} [Fintype V] [LinearOrder V]
    {p b s k : ℕ} {D : Set (Finset (Equiv.Perm V))}
    (plan : RandomRecovery μ rankComparisonBit D t q)
    (all : ∀ A, A.card = k → A ∈ D) (room : RankSlopeRoom (Fintype.card V) p b s k) :
    2 * (Nat.factorial b)^(p*s) ≤ 3 * 2^(q*t) := by
  obtain ⟨H,size,member,limit⟩ := greedyRankSlopeFamily (V := V) p b s k room
  rw [← size]
  exact plan.count H (fun A ha => all A (member A ha)) _ (limit t q)

end WeakBatch

end RankingsWithoutFrequencies.Foundations.Choice
