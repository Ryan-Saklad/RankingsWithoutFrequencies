module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCostArithmetic
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBeta
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostLower
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Explicit upper and lower constants for deterministic recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

/-- The same decision tree works unchanged on a subclass of populations. -/
theorem WeakBatch.Solves.subset {X I O : Type*} {w : X → I → Bool}
    {W E : Set (Finset X)} {good : Finset X → O → Prop} {t q : ℕ}
    (plan : Solves w W good t q) (sub : E ⊆ W) : Solves w E good t q := by
  obtain ⟨T,paths,ok⟩ := plan
  exact ⟨T,paths,fun A ha => ok A (sub ha)⟩

namespace WeakJoin

variable {k t : ℕ}

/-- At the known-size threshold the admissible family contains every
support of size k. -/
theorem known_rank_family (V : Type*) (hk : 1 ≤ k) (wide : knownWidth k ≤ t) :
    Admissible t k ∧
      {A : Finset (Equiv.Perm V) | A.card = k} ⊆ rankPopulations V t k := by
  have h := knownWidth_le_iff.mp wide
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  intro A ha
  have size : A.card = k := ha
  exact ⟨card_pos.mp (hk.trans size.ge),size.le,Or.inr size⟩

/-- At the capped-size threshold the admissible family contains every
nonempty support of size at most k. -/
theorem cap_rank_family (V : Type*) (hk : 1 ≤ k) (wide : capWidth k ≤ t) :
    Admissible t k ∧
      {A : Finset (Equiv.Perm V) | A.Nonempty ∧ A.card ≤ k} ⊆ rankPopulations V t k := by
  have h := capWidth_le_iff.mp wide
  exact ⟨⟨by omega, by omega, by omega⟩,fun _ ha => ⟨ha.1,ha.2,Or.inl (by omega)⟩⟩

theorem roundCost_le (t k : ℕ) : (roundCost t k : ℝ) ≤ 1913 := by
  exact_mod_cast (min_le_left 1913 ((k+1)*t))

end WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Use all unordered pairs for n/k ≤ 8 and grouped sorting with
blocks of size k above that ratio. In both cases at most 3G support
extensions suffice. -/
theorem greedyRankWideRoundCost : GreedyRankWideRoundCost V := by
  intro t k hn hk width
  let n := Fintype.card V
  have strategy :
      ∃ m : ℕ, Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t
        (roundCost t k * m) ∧ (m : ℝ) ≤ 3 * recoveryLogScale n k := by
    rcases le_total ((n : ℝ)/k) 8 with le | ge
    · exact ⟨_,all_pairs_strategy width,all_pairs_rounds_le hk width.2.1 le⟩
    · exact ⟨_,merge_size_strategy width hk,grouped_rounds_le hn hk ge⟩
  obtain ⟨m,plan,cost⟩ := strategy
  have pos : 0 ≤ recoveryLogScale n k := by
    have l := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show 1 ≤ 1+(n : ℝ)/k from le_add_of_nonneg_right (by positivity))
    unfold recoveryLogScale
    positivity
  have bound : (↑(roundCost t k * m) : ℝ) ≤ 3 * roundCost t k * recoveryLogScale n k := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)).trans_eq (by ring)
  refine ⟨_,plan,bound,bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [roundCost_le t k]) pos

/-- The explicit upper bound applies at every width above the uniform
threshold. The information lower bound applies at all widths through k. -/
theorem greedyRankWideCost : GreedyRankWideCost V := by
  refine ⟨?_,greedyRankCostLower⟩
  intro k t hn hk
  constructor
  · intro wide
    obtain ⟨width,sub⟩ := known_rank_family V hk wide
    obtain ⟨q,plan,_,cost⟩ := greedyRankWideRoundCost (V := V) t k (by omega) hk width
    exact ⟨q,plan.subset sub,cost⟩
  · intro wide
    obtain ⟨width,sub⟩ := cap_rank_family V hk wide
    obtain ⟨q,plan,_,cost⟩ := greedyRankWideRoundCost (V := V) t k (by omega) hk width
    exact ⟨q,plan.subset sub,cost⟩

end RankingsWithoutFrequencies.Foundations.Choice
