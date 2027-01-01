module

public import RankingsWithoutFrequencies.Foundations.Choice.UniformRankMenuSeedStatement
public import RankingsWithoutFrequencies.Foundations.Choice.IntegralRankFlow

@[expose] public section

/-! Integral upper-sum inversion and path decomposition give uniform finite realizations
of separate menu laws. The equal-menu-probability case recovers the seed size underlying
min-wise independent permutations in Takei, Itoh and Shinozaki (2000). -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem scale_rankEdgeMass_integral (p : Equiv.Perm V → ℝ) (K : ℕ)
    (grid : ∀ S i, ∃ m : ℕ, (K : ℝ) * rankMenuMass p S i = m) (i : V) (A : Finset V) :
    ∃ z : ℤ, (K : ℝ) * rankEdgeMass p i A = z := by
  refine Finset.strongDownwardInductionOn A (n := Fintype.card V) ?_ (card_le_univ _)
  intro A ih _
  by_cases hi : i ∈ A
  · let S : RankMenu V := ⟨A, ⟨i, hi⟩⟩
    let supersets := univ.filter (fun B : Finset V => A ⊆ B)
    have here : A ∈ supersets := mem_filter.2 ⟨mem_univ _, subset_rfl⟩
    have rest (B : Finset V) (hb : B ∈ supersets.erase A) :
        ∃ z : ℤ, (K : ℝ) * rankEdgeMass p i B = z := by
      have h := mem_erase.1 hb
      exact ih (card_le_univ _) (Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 h.2).2, h.1.symm⟩)
    choose z hz using rest
    obtain ⟨m, hm⟩ := grid S i
    have hm' : (K : ℝ) * (∑ B ∈ supersets, rankEdgeMass p i B) = (m : ℝ) := by
      simpa only [rankMenuMass_zeta p S i hi] using hm
    have hrest : (∑ B ∈ (supersets.erase A).attach, ((z B B.2 : ℤ) : ℝ)) =
        ∑ B ∈ supersets.erase A, (K : ℝ) * rankEdgeMass p i B := by
      rw [← sum_attach (supersets.erase A) (fun B => (K : ℝ) * rankEdgeMass p i B)]
      exact sum_congr rfl fun B _ => (hz B B.2).symm
    refine ⟨(m : ℤ) - ∑ B ∈ (supersets.erase A).attach, z B B.2, ?_⟩
    push_cast
    rw [hrest, ← mul_sum]
    rw [← sum_erase_add supersets _ here, mul_add] at hm'
    linarith
  · exact ⟨0, by simp [rankEdgeMass_eq_zero_of_notMem p i A hi]⟩

private theorem rankEdgeMass_balance (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (A : Finset V) :
    (∑ i, rankEdgeMass p i A) + (if A = ∅ then 1 else 0) =
    (∑ i ∈ univ.filter (· ∉ A), rankEdgeMass p i (insert i A)) + (if A = univ then 1 else 0) := by
  have mass (i : V) (B : Finset V) :
      rankEdgeMass p i B = ∑ r, p r * (rankPathEdge r i B : ℝ) := by
    simp [rankEdgeMass, eventMass_def, rankPathEdge, apply_ite]
  have sum_mass (inds : Finset V) (edge : V → Finset V) :
      (∑ i ∈ inds, rankEdgeMass p i (edge i)) =
        ∑ r, p r * ∑ i ∈ inds, (rankPathEdge r i (edge i) : ℝ) := by
    simp only [mass, mul_sum]
    exact sum_comm
  have add_const (F : Equiv.Perm V → ℝ) (c : ℝ) :
      (∑ r, p r * F r) + c = ∑ r, p r * (F r + c) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp.sum_eq_one, one_mul]
  rw [sum_mass univ (fun _ => A), sum_mass (univ.filter (· ∉ A)) (fun i => insert i A)]
  rw [add_const, add_const]
  apply sum_congr rfl
  intro r _
  congr 1
  have h := congrArg (fun n : ℕ => (n : ℝ)) ((rankPathEdge_integralFlow r).balance A)
  simpa [rankFlowOutgoing, apply_ite] using h

/-- If a ranking law puts every reported menu share on a common grid, scaling its
edge masses by the same denominator gives a nonnegative integral ranking flow. -/
theorem exists_integralRankFlow (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (K : ℕ)
    (grid : ∀ S i, ∃ m : ℕ, (K : ℝ) * rankMenuMass p S i = m) :
    ∃ f : V → Finset V → ℕ, IntegralRankFlow f K ∧
      ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A := by
  have edge_integer (i : V) (A : Finset V) : ∃ m : ℕ, (K : ℝ) * rankEdgeMass p i A = m := by
    obtain ⟨z, hz⟩ := scale_rankEdgeMass_integral p K grid i A
    have h0 : (0 : ℝ) ≤ z := hz ▸ mul_nonneg (Nat.cast_nonneg K) (eventMass_nonneg hp.nonneg _)
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hcast := Int.toNat_of_nonneg hz0
    exact ⟨z.toNat, hz.trans (by exact_mod_cast hcast.symm)⟩
  choose f hf using edge_integer
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · intro i A hi
    have h := hf i A
    rw [rankEdgeMass_eq_zero_of_notMem p i A hi, mul_zero] at h
    exact_mod_cast h.symm
  · intro A
    have h := congrArg (fun t : ℝ => (K : ℝ) * t) (rankEdgeMass_balance p hp A)
    have indicator (P : Prop) [Decidable P] : (K : ℝ) * (if P then 1 else 0) =
        ((if P then K else 0 : ℕ) : ℝ) := by
      by_cases hP : P <;> simp [hP]
    simp only [mul_add, mul_sum, hf, indicator, ← Nat.cast_sum, ← Nat.cast_add] at h
    exact Nat.cast_injective (R := ℝ) h

/-- Scaling an event probability under a finite uniform ranking seed by the seed
size counts the seed values whose ranking satisfies the event. -/
theorem uniform_rank_seed_counts {K : ℕ} (hK : 0 < K)
    (rankings : Fin K → Equiv.Perm V) (event : Set (Equiv.Perm V)) :
    (K : ℝ) * eventMass (pushMass rankings (uniformVec (Fin K))) event =
      ↑(∑ k, if rankings k ∈ event then (1 : ℕ) else 0) := by
  have h := pushMass_integral rankings (uniformVec (Fin K)) (fun r => if r ∈ event then 1 else 0)
  have h' : eventMass (pushMass rankings (uniformVec (Fin K))) event =
      ∑ k, if rankings k ∈ event then 1 / (K : ℝ) else 0 := by
    simpa [eventMass_def, Fintype.card_fin, mul_ite] using h
  rw [h', mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : rankings k ∈ event <;> simp [hk, ne_of_gt (Nat.cast_pos.2 hK : (0 : ℝ) < K)]

/-- The scaled edge loads under a finite uniform ranking seed count the paths
through each edge, with multiplicity. -/
theorem uniform_rank_seed_edge_counts {K : ℕ} (hK : 0 < K)
    (rankings : Fin K → Equiv.Perm V) (i : V) (A : Finset V) :
    (K : ℝ) * rankEdgeMass (pushMass rankings (uniformVec (Fin K))) i A =
      ↑(∑ k, rankPathEdge (rankings k) i A) := by
  rw [rankEdgeMass, uniform_rank_seed_counts hK rankings]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases hk : rankLowerSet (rankings k) i = A <;> simp [rankPathEdge, hk]

/-- A finite uniform seed exactly reproduces all separate menu reports precisely when
its size clears the denominator of every report. The induced full-ranking law may differ. -/
theorem rankMenuMass_uniform_seed_iff : UniformRankMenuSeedCriterion V := by
  intro p hp K hK
  constructor
  · rintro ⟨rankings, reports⟩ S i
    rw [← reports S i]
    exact ⟨_, uniform_rank_seed_counts hK rankings {r | rankMenuChoice r S = i}⟩
  · intro grid
    obtain ⟨f, hflow, hf⟩ := exists_integralRankFlow p hp K grid
    obtain ⟨rankings, actual⟩ := integralRankFlow_decomposition f K hflow
    refine ⟨rankings, (rankEdgeMass_eq_iff _ _).1 (fun i A => ?_)⟩
    have h := uniform_rank_seed_edge_counts hK rankings i A
    rw [actual i A, ← hf i A] at h
    exact mul_left_cancel₀ (ne_of_gt (Nat.cast_pos.2 hK : (0 : ℝ) < K)) h

end RankingsWithoutFrequencies.Foundations.Choice
