module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMassStatement
public import RankingsWithoutFrequencies.Foundations.Probability.Bridges
public import RankingsWithoutFrequencies.Foundations.Combinatorics.Moebius
import Mathlib.Tactic

@[expose] public section

/-! # Identification of Boolean-lattice edge masses

The edge masses are the Block–Marschak coordinates for a law of strict orders.
The identification uses the upper-sum transformation on the Boolean lattice.
See J. C. Falmagne, *A representation theorem for finite random scale systems*
(1978), and S. Fiorini, *A short proof of a theorem of Falmagne* (2004).
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

@[simp] theorem mem_rankLowerSet (r : Equiv.Perm V) (i j : V) :
    j ∈ rankLowerSet r i ↔ r j ≤ r i := by
  simp [rankLowerSet]

/-- Distinct positions in a strict ranking have distinct remaining sets. -/
theorem rankLowerSet_injective (r : Equiv.Perm V) : Function.Injective (rankLowerSet r) := by
  intro i j he
  have hij : i ∈ rankLowerSet r j := he ▸ (mem_rankLowerSet r i i).2 le_rfl
  have hji : j ∈ rankLowerSet r i := he.symm ▸ (mem_rankLowerSet r j j).2 le_rfl
  exact r.injective (le_antisymm ((mem_rankLowerSet r j i).1 hij) ((mem_rankLowerSet r i j).1 hji))

/-- A reported winner belongs to its menu and is at least as high as every
retained alternative in the same ranking. -/
theorem rankMenuChoice_eq_iff_subset_rankLowerSet (r : Equiv.Perm V)
    (S : RankMenu V) (i : V) :
    rankMenuChoice r S = i ↔ i ∈ S.1 ∧ S.1 ⊆ rankLowerSet r i := by
  constructor
  · rintro rfl
    refine ⟨rankMenuChoice_mem r S, ?_⟩
    intro j hj
    exact (mem_rankLowerSet r _ j).2 (rankMenuChoice_le r S hj)
  · rintro ⟨hi, h⟩
    exact rankMenuChoice_eq_of_mem_max r S hi fun j hj => (mem_rankLowerSet r i j).1 (h hj)

/-- The probability of choosing a member of a menu is the upper sum of the
edge masses whose remaining sets contain the entire menu. -/
theorem rankMenuMass_zeta (p : Equiv.Perm V → ℝ) (S : RankMenu V) (i : V) (hi : i ∈ S.1) :
    rankMenuMass p S i = ∑ A ∈ univ.filter (fun A => S.1 ⊆ A), rankEdgeMass p i A := by
  classical
  have hf (A : Finset V) : rankEdgeMass p i A = pushMass (fun r => rankLowerSet r i) p A := by
    rw [rankEdgeMass, eventMass_def, pushMass]
    rfl
  have h := pushMass_integral (fun r : Equiv.Perm V => rankLowerSet r i) p
    (fun A : Finset V => if S.1 ⊆ A then 1 else 0)
  simpa [rankMenuMass, eventMass_def, rankMenuChoice_eq_iff_subset_rankLowerSet, hi,
    ← sum_filter, mul_ite, ← hf] using h.symm

/-- A token outside the menu is never selected. -/
theorem rankMenuMass_eq_zero_of_notMem (p : Equiv.Perm V → ℝ) (S : RankMenu V)
    (i : V) (hi : i ∉ S.1) : rankMenuMass p S i = 0 := by
  classical
  simp [rankMenuMass, eventMass_def, rankMenuChoice_eq_iff_subset_rankLowerSet, hi]

/-- An edge deleting a token outside the remaining set has zero mass. -/
theorem rankEdgeMass_eq_zero_of_notMem (p : Equiv.Perm V → ℝ) (i : V)
    (A : Finset V) (hi : i ∉ A) : rankEdgeMass p i A = 0 := by
  classical
  have impossible (r : Equiv.Perm V) : rankLowerSet r i ≠ A := by
    intro h
    exact hi (h ▸ (mem_rankLowerSet r i i).2 le_rfl)
  simp [rankEdgeMass, eventMass_def, impossible]

/-- Complete separate menu reports identify exactly the full edge-mass table,
including impossible edges of mass zero. -/
theorem rankEdgeMass_eq_iff (p q : Equiv.Perm V → ℝ) :
    (∀ i A, rankEdgeMass p i A = rankEdgeMass q i A) ↔
      (∀ S i, rankMenuMass p S i = rankMenuMass q S i) := by
  classical
  constructor
  · intro h S i
    by_cases hi : i ∈ S.1
    · simp only [rankMenuMass_zeta p S i hi, rankMenuMass_zeta q S i hi, h]
    · rw [rankMenuMass_eq_zero_of_notMem p S i hi, rankMenuMass_eq_zero_of_notMem q S i hi]
  · intro reports i A
    by_cases hi : i ∈ A
    · -- upper-sum inversion on the subset lattice: the reports give every upper sum
      -- of the difference at a set containing `i`, and the Möbius weights `μ(A, B)`
      -- vanish unless `A ⊆ B`
      have upper (B : Finset V) (hB : i ∈ B) :
          (∑ C, if B ≤ C then rankEdgeMass p i C - rankEdgeMass q i C else 0) = 0 := by
        have h := reports ⟨B, ⟨i, hB⟩⟩ i
        rw [rankMenuMass_zeta p _ i hB, rankMenuMass_zeta q _ i hB, ← sub_eq_zero,
          ← sum_sub_distrib, sum_filter] at h
        simp only at h
        refine Eq.trans (sum_congr rfl fun C _ => ?_) h
        by_cases hC : B ⊆ C <;> simp [hC]
      have inv := Combinatorics.eq_sum_mu_mul_upperSum
        (fun C => rankEdgeMass p i C - rankEdgeMass q i C) A
      have zero : ∑ B, IncidenceAlgebra.mu ℝ A B *
          (∑ C, if B ≤ C then rankEdgeMass p i C - rankEdgeMass q i C else 0) = 0 := by
        refine sum_eq_zero fun B _ => ?_
        by_cases hAB : A ≤ B
        · rw [upper B (hAB hi), mul_zero]
        · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hAB, zero_mul]
      linarith
    · rw [rankEdgeMass_eq_zero_of_notMem p i A hi, rankEdgeMass_eq_zero_of_notMem q i A hi]

/-- The visiting mass of a remaining set is its total outgoing mass, since at
most one token is deleted at any particular remaining set in a strict order. -/
theorem rankVertexMass_eq_eventMass (p : Equiv.Perm V → ℝ) (A : Finset V) :
    rankVertexMass p A = eventMass p {r | ∃ i, rankLowerSet r i = A} := by
  classical
  simp only [rankVertexMass, rankEdgeMass, eventMass_def, Set.mem_ofPred_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases h : ∃ i, rankLowerSet r i = A
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [hi, show ∃ j, rankLowerSet r j = A from ⟨i, hi⟩]
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (rankLowerSet_injective r (hj.trans hi.symm)))
    · simp
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i _ => ite_eq_right (fun hi => h ⟨i, hi⟩)

/-- Every strict order starts at the full remaining set. -/
theorem rankVertexMass_univ [Nonempty V] (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) :
    rankVertexMass p univ = 1 := by
  have visits (r : Equiv.Perm V) : ∃ i, rankLowerSet r i = univ := by
    let k : V := univ.max' univ_nonempty
    refine ⟨r.symm k, ?_⟩
    ext j
    simp only [mem_rankLowerSet, Equiv.apply_symm_apply, mem_univ, iff_true]
    exact le_max' _ _ (mem_univ (r j))
  have all : {r : Equiv.Perm V | ∃ i, rankLowerSet r i = univ} = Set.univ := by
    ext r
    simp [visits]
  rw [rankVertexMass_eq_eventMass, all, eventMass_univ, hp.sum_eq_one]

/-- Finite rank-menu masses agree with the usual pushforward of a PMF under
its chosen-menu winner. -/
theorem rankMenuMass_ofPMF (p : PMF (Equiv.Perm V)) (S : RankMenu V) (i : V) :
    rankMenuMass (ofPMF p) S i = ofPMF (p.map (fun r => rankMenuChoice r S)) i := by
  classical
  rw [ofPMF_map, rankMenuMass, eventMass_def, pushMass]
  rfl

theorem rankMenuEdgeMassIdentification : RankMenuEdgeMassIdentification V :=
  rankEdgeMass_eq_iff

end RankingsWithoutFrequencies.Foundations.Choice
