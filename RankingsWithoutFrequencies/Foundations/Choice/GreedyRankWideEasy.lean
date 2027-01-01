module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideUpperStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Width regimes requiring no external sorting result -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

namespace WeakJoin

variable {n k t : ℕ}

theorem logb_two_linear {x : ℝ} (hx : 0 ≤ x) : Real.logb 2 (1+x) ≤ 2*x := by
  linarith [logb_two_add_one_le hx]

theorem wideLogScale_one_le (n k t : ℕ) : 1 ≤ wideLogScale n k t := by
  unfold wideLogScale
  exact le_add_of_nonneg_right (div_nonneg
    (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity)))
    (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity))))

/-- When t ≤ k, the logarithm in the denominator is at most 2/n. -/
theorem wideLogScale_narrow_upper (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (narrow : t ≤ k) : recoveryLogScale n k ≤ 2 * wideLogScale n k t := by
  let R := Real.logb 2 (1+(n : ℝ)/k)
  let S := Real.logb 2 (1+(t : ℝ)/(k*n))
  have r : 0 ≤ R := Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity))
  have s : 0 < S := Real.logb_pos (by norm_num) (lt_add_of_pos_right _ (by positivity))
  have len : (n : ℝ)*S ≤ 2 := by
    calc
      _ ≤ n*(2*((t : ℝ)/(k*n))) :=
        mul_le_mul_of_nonneg_left (logb_two_linear (by positivity)) (Nat.cast_nonneg _)
      _ = 2*((t : ℝ)/k) := by field_simp
      _ ≤ 2 := by
        have a : (t : ℝ)/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast narrow)
        linarith
  have h : (n : ℝ)*R ≤ 2*(R/S) := by
    rw [← mul_div_assoc,le_div_iff₀ s]
    linarith [mul_le_mul_of_nonneg_right len r]
  change 1 + (n : ℝ)*R ≤ 2*(1+R/S)
  linarith

/-- For n/k at most forty, a chord of the logarithm gives a uniform
linear lower bound on the numerator of Ψ. -/
theorem wideLogScale_dense_upper (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (dense : n ≤ 40*k) : (↑(n*n ⌈/⌉ t) : ℝ) ≤ 16 * wideLogScale n k t := by
  let a := (n : ℝ)/k
  let x := (t : ℝ)/(k*n)
  let R := Real.logb 2 (1+a)
  let S := Real.logb 2 (1+x)
  have ap : 0 < a := by unfold a; positivity
  have xp : 0 < x := by unfold x; positivity
  have s : 0 < S := Real.logb_pos (by norm_num) (lt_add_of_pos_right _ xp)
  have cap : a ≤ 40 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast dense)
  have chord : a ≤ 8*R := logb_chord ap.le (by norm_num) (by norm_num) cap (by
    have h := logb_two_of_pow_le (x := 1+40) 5 (by norm_num)
    norm_num at h
    norm_num
    linarith)
  have h : a/x ≤ 16*(R/S) := by
    rw [← mul_div_assoc,div_le_div_iff₀ xp s]
    have scale : S ≤ 2*x := logb_two_linear xp.le
    linarith only [mul_le_mul_of_nonneg_left scale ap.le, mul_le_mul_of_nonneg_right chord xp.le]
  have eq : a/x = (n : ℝ)*n/t := by unfold a x; field_simp
  have rounded := (rounded_ratio (n*n) ht).2
  rw [Nat.cast_mul, ← eq] at rounded
  change _ ≤ 16*(1+R/S)
  linarith

end WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The answer to all unordered pairs determines the population even
when it is empty. -/
theorem greedyRankWideSingle : GreedyRankWideSingle V := by
  intro t ht
  let L := blockComparisons (univ : Finset V)
  have len : L.card ≤ t := by simpa [L,blockComparisons_card] using ht
  have sub (A B : Finset (Equiv.Perm V))
      (eq : reply rankComparisonBit A L = reply rankComparisonBit B L) : A ⊆ B := by
    intro r hr
    obtain ⟨s,hs,words⟩ := match_word eq hr
    have all := blockComparisons_complete univ (r := s) (s := r)
      (funext fun i => words i.1 i.2)
    have same : s = r := by
      apply rank_eq_of_comparisons
      intro a b
      have bit := congrFun all ⟨(a,b),mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
      simpa [WeakBatch.code, rankComparisonBit] using bit
    exact same ▸ hs
  refine Solves.round {L} (by simpa) (k := 0) (by simp) ?_
  intro A _
  refine Solves.constant A ?_
  intro B hb
  have eq := hb.2 L (mem_singleton_self _)
  exact Subset.antisymm (sub A B eq) (sub B A eq.symm)

/-- Direct all-pairs queries, grouped sorting, and one complete query
suffice for the corresponding easy width regimes. -/
theorem greedyRankWideEasy : GreedyRankWideEasy V := by
  intro k t hn hk width easy
  let n := Fintype.card V
  have pos := wideLogScale_one_le n k t
  rcases easy with narrow | dense | complete
  · obtain ⟨q,plan,_,cost⟩ := greedyRankWideRoundCost (V := V) t k hn hk width
    refine ⟨q,plan,cost.trans ?_⟩
    linarith only [wideLogScale_narrow_upper (n := n) hn hk width.1 narrow,pos]
  · refine ⟨_,all_pairs_strategy width,?_⟩
    have pairs : n.choose 2 ≤ n*n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
    have cmp : n.choose 2 ⌈/⌉ t ≤ n*n ⌈/⌉ t :=
      (ceilDiv_le_iff_le_mul width.1).mpr (pairs.trans ((ceilDiv_le_iff_le_mul width.1).mp le_rfl))
    have rounded := (Nat.cast_le.mpr cmp).trans (wideLogScale_dense_upper hn hk width.1 dense)
    rw [Nat.cast_mul]
    refine (mul_le_mul (roundCost_le t k) rounded (by positivity) (by norm_num)).trans_eq ?_
    ring
  · exact ⟨1,(greedyRankWideSingle (V := V) t complete).subset (Set.subset_univ _),
      by norm_num; linarith only [pos]⟩

end RankingsWithoutFrequencies.Foundations.Choice
