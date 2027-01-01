module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionGrowth
import Mathlib.Tactic

@[expose] public section

/-! # Completing integral flows of marked prefixes to full ranking observations -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPrefix

open RankingsWithoutFrequencies.Foundations.Probability Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
variable (ok : V → Finset V → Prop)
variable {upper : Bool} {f g : V → Finset V → ℕ} {K J : ℕ}

/-- Removing a marked path consumes the prefix mark and a compatible full path.
After the first failure all subsequent edges use unreserved capacity. -/
theorem take_one (flow : IntegralRankFlow f (K+1)) (feas : Feasible ok upper f g (J+1)) :
    ∃ (r : Equiv.Perm V) (rest left : V → Finset V → ℕ), r ∈ target ok upper ∧
      IntegralRankFlow rest K ∧ Feasible ok upper rest left J ∧
      ∀ i A, rest i A + rankPathEdge r i A = f i A := by
  obtain ⟨r, hit, use⟩ := grow ok flow feas (Nat.succ_pos J)
  have positive (i : V) : 0 < f i (rankLowerSet r i) := by
    have h := use i (mem_univ _)
    have b := feas.bound i (rankLowerSet r i)
    dsimp only at h
    split at h <;> omega
  obtain ⟨rest, hf, split⟩ := flow.take_path r positive
  let left (i : V) (A : Finset V) := g i A - mark ok r i A
  have check (i : V) (A : Finset V) :
      left i A + mark ok r i A = g i A ∧ left i A ≤ rest i A := by
    have b := feas.bound i A
    have e := split i A
    by_cases he : rankLowerSet r i = A
    · subst A
      have used := use i (mem_univ _)
      dsimp only at used
      simp only [left, mark, rankPathEdge, ite_true] at e ⊢
      by_cases cleanB : clean ok r ((rankLowerSet r i).erase i)
      · rw [ite_eq_left cleanB] at used ⊢
        omega
      · rw [ite_eq_right cleanB] at used ⊢
        omega
    · simp [left, mark, rankPathEdge, he] at e ⊢
      omega
  refine ⟨r, rest, left, hit, hf, ⟨fun i A => (check i A).2, ?_, ?_⟩, split⟩
  · intro i A up bad
    simp [left, feas.valid i A up bad]
  intro A stop
  have inbound : (∑ i, if ok i A then left i A else 0) +
      (∑ i, if ok i A then mark ok r i A else 0) =
      ∑ i, if ok i A then g i A else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : ok i A <;> simp [h, (check i A).1]
  have outbound : rankFlowOutgoing left A + rankFlowOutgoing (mark ok r) A =
      rankFlowOutgoing g A := by
    simp only [rankFlowOutgoing, ← sum_add_distrib, fun i B => (check i B).1]
  have full := feas.balance A stop
  have one := mark_balance ok r upper hit A stop
  rw [← inbound, ← outbound] at full
  by_cases h : A = ∅ <;> simp only [h, ite_true, ite_false] at full one ⊢ <;> omega

/-- Any integral marked flow of value J gives K complete ranking paths with
the requested edge totals and at least J answers of the requested kind. -/
theorem pack (flow : IntegralRankFlow f K) (feas : Feasible ok upper f g J) :
    ∃ seed : Fin K → Equiv.Perm V,
      (∀ i A, (∑ k, rankPathEdge (seed k) i A) = f i A) ∧
      J ≤ ∑ k, if seed k ∈ target ok upper then 1 else 0 := by
  induction J generalizing K f g with
  | zero =>
    obtain ⟨seed, agree⟩ := integralRankFlow_decomposition (V := V) f K flow
    exact ⟨seed, agree, Nat.zero_le _⟩
  | succ J ih =>
    cases K with
    | zero =>
      obtain ⟨r, _, used⟩ := grow ok flow feas (Nat.succ_pos J)
      obtain ⟨i⟩ := ‹Nonempty V›
      have h := used i (mem_univ i)
      have b := feas.bound i (rankLowerSet r i)
      have z := rank_flow_value_zero f flow (rankLowerSet r i) i
      dsimp only at h
      split at h <;> omega
    | succ K =>
      obtain ⟨r, rest, left, hit, tail, good, split⟩ := take_one ok flow feas
      obtain ⟨seed, agree, count⟩ := ih tail good
      refine ⟨Fin.cons r seed, ?_, ?_⟩
      · intro i A
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, agree]
        rw [Nat.add_comm, split]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_left hit]
        omega

/-- Turning the seed into a probability vector preserves the separate table
and turns the lower count bound into an event probability guarantee. -/
theorem empirical (flow : IntegralRankFlow f K) (feas : Feasible ok upper f g J)
    {p : Equiv.Perm V → ℝ} (hK : 0 < K)
    (loads : ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A) :
    ∃ q ∈ empiricalRankFits p K, (J : ℝ) ≤ K * eventMass q (target ok upper) := by
  obtain ⟨seed, agree, count⟩ := pack ok flow feas
  refine ⟨_, ⟨seed, rfl, rankSeed_fits_of_counts hK loads seed agree⟩, ?_⟩
  rw [uniform_rank_seed_counts hK seed]
  exact_mod_cast count

end RankingsWithoutFrequencies.Foundations.Choice.RankPrefix
