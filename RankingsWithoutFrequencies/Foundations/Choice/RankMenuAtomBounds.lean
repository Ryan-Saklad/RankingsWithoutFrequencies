module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMass
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuAtomBoundsStatement
import Mathlib.Tactic

@[expose] public section

/-! # Bounds on one ranking atom from complete menu marginals

The lower bound is the safe-path excess of S. Khan et al., *Improving RNA
Assembly via Safety and Completeness in Flow Decompositions* (2022), §3,
<https://doi.org/10.1089/cmb.2022.0261>. Here the argument is directly on laws
of strict orders. Any different order omits the target edge at the first
remaining set where its deletion differs.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Every distinct order has a greatest rank whose token differs from the
reference order. All tokens strictly above that rank agree. -/
theorem exists_rankFirstDifference {r σ : Equiv.Perm V} (different : r ≠ σ) :
    ∃ k : V, r.symm k ≠ σ.symm k ∧ ∀ t : V, k < t → r.symm t = σ.symm t := by
  classical
  have bad : ∃ k : V, r.symm k ≠ σ.symm k := by
    by_contra! hall
    have hs : r.symm = σ.symm := Equiv.ext hall
    exact different (by simpa using congrArg (fun s : Equiv.Perm V => s.symm) hs)
  let ds := univ.filter fun k : V => r.symm k ≠ σ.symm k
  have hds : ds.Nonempty := by
    obtain ⟨k, hk⟩ := bad
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  let k := ds.max' hds
  have hk : k ∈ ds := max'_mem ds hds
  refine ⟨k, (mem_filter.mp hk).2, ?_⟩
  intro t h
  by_contra ne
  have ht : t ∈ ds := mem_filter.mpr ⟨mem_univ _, ne⟩
  exact (not_lt_of_ge (le_max' ds t ht)) h

/-- Agreement above a rank forces the two paths to meet at its remaining set. -/
theorem rankLowerSet_eq_of_agree_above (r σ : Equiv.Perm V) (k : V)
    (coincide : ∀ t : V, k < t → r.symm t = σ.symm t) :
    rankLowerSet r (r.symm k) = rankLowerSet σ (σ.symm k) := by
  ext a
  simp only [mem_rankLowerSet, Equiv.apply_symm_apply]
  constructor
  · intro hr
    by_contra hs
    have agree := congrArg r (coincide _ (lt_of_not_ge hs))
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at agree
    exact hs (agree.symm ▸ hr)
  · intro hs
    by_contra hr
    have agree := congrArg σ (coincide _ (lt_of_not_ge hr))
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at agree
    exact hr (agree ▸ hs)

/-- Every different order visits a target remaining set without taking its target edge. -/
theorem exists_rankPathExit {r σ : Equiv.Perm V} (different : r ≠ σ) :
    ∃ i, (∃ j, rankLowerSet r j = rankLowerSet σ i) ∧
      rankLowerSet r i ≠ rankLowerSet σ i := by
  obtain ⟨k, hbad, coincide⟩ := exists_rankFirstDifference different
  have same := rankLowerSet_eq_of_agree_above r σ k coincide
  refine ⟨σ.symm k, ⟨r.symm k, same⟩, ?_⟩
  intro he
  exact hbad (rankLowerSet_injective r (same.trans he.symm))

/-- The excess of the candidate's edge masses over the intervening vertex
masses is a lower bound on its atom, clipped at zero. -/
theorem rankAtomLowerBound_le (p : Equiv.Perm V → ℝ) (hp : IsProbVec p)
    (σ : Equiv.Perm V) : rankAtomLowerBound p σ ≤ p σ := by
  classical
  let edge (r : Equiv.Perm V) (i : V) : ℝ :=
    if rankLowerSet r i = rankLowerSet σ i then p r else 0
  let visit (r : Equiv.Perm V) (i : V) : ℝ :=
    if ∃ j, rankLowerSet r j = rankLowerSet σ i then p r else 0
  have pointwise (r : Equiv.Perm V) : p r + (∑ i, edge r i) - (∑ i, visit r i) ≤
      if r = σ then p r else 0 := by
    by_cases hr : r = σ
    · subst r
      have all (i : V) : ∃ j, rankLowerSet σ j = rankLowerSet σ i := ⟨i, rfl⟩
      simp [edge, visit, all]
    · rw [ite_eq_right hr]
      obtain ⟨i, hi, he⟩ := exists_rankPathExit hr
      have nonneg (j : V) : 0 ≤ visit r j - edge r j := by
        by_cases hj : rankLowerSet r j = rankLowerSet σ j
        · simp [visit, edge, hj, show ∃ k, rankLowerSet r k = rankLowerSet σ j from ⟨j, hj⟩]
        · by_cases hv : ∃ k, rankLowerSet r k = rankLowerSet σ j <;> simp [visit, edge, hj, hv, hp.nonneg]
      have contribution : visit r i - edge r i = p r := by simp [visit, edge, hi, he]
      have bound : visit r i - edge r i ≤ ∑ j, (visit r j - edge r j) :=
        single_le_sum (f := fun j => visit r j - edge r j) (fun j _ => nonneg j) (mem_univ i)
      rw [contribution, sum_sub_distrib] at bound
      linarith
  unfold rankAtomLowerBound
  refine max_le (hp.nonneg σ) ?_
  calc
    1 + (∑ i, rankEdgeMass p i (rankLowerSet σ i)) - ∑ i, rankVertexMass p (rankLowerSet σ i) =
        ∑ r, (p r + (∑ i, edge r i) - ∑ i, visit r i) := by
      rw [sum_sub_distrib, sum_add_distrib, hp.sum_eq_one,
        sum_comm (s := (univ : Finset (Equiv.Perm V))),
        sum_comm (s := (univ : Finset (Equiv.Perm V)))]
      simp only [edge, visit, rankEdgeMass, rankVertexMass_eq_eventMass, eventMass_def, Set.mem_ofPred_eq]
    _ ≤ ∑ r, if r = σ then p r else 0 := sum_le_sum fun r _ => pointwise r
    _ = p σ := by simp

/-- The unit source mass cancels in the excess formula. Its other vertex
terms are precisely the remaining sets encountered after the first deletion. -/
theorem rankAtomLowerBound_eq_internal [Nonempty V] (p : Equiv.Perm V → ℝ)
    (hp : IsProbVec p) (σ : Equiv.Perm V) (top : V) (htop : rankLowerSet σ top = univ) :
    rankAtomLowerBound p σ = max 0 ((∑ i, rankEdgeMass p i (rankLowerSet σ i)) -
      ∑ i ∈ univ.erase top, rankVertexMass p (rankLowerSet σ i)) := by
  unfold rankAtomLowerBound
  rw [← sum_erase_add univ (fun i => rankVertexMass p (rankLowerSet σ i)) (mem_univ top),
    htop, rankVertexMass_univ p hp]
  congr 1
  ring

/-- An atom is bounded above by the mass of each edge it traverses. -/
theorem rankAtom_le_rankEdgeMass (p : Equiv.Perm V → ℝ) (hp : IsProbVec p)
    (σ : Equiv.Perm V) (i : V) : p σ ≤ rankEdgeMass p i (rankLowerSet σ i) := by
  classical
  have singleton : eventMass p {σ} = p σ := by
    simp [eventMass_def]
  rw [← singleton]
  apply eventMass_mono hp.nonneg
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  rfl

/-- The lightest edge along the candidate path bounds its atom. -/
theorem rankAtom_le_rankAtomUpperBound [Nonempty V] (p : Equiv.Perm V → ℝ)
    (hp : IsProbVec p) (σ : Equiv.Perm V) : p σ ≤ rankAtomUpperBound p σ := by
  classical
  unfold rankAtomUpperBound
  apply le_min'
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  exact rankAtom_le_rankEdgeMass p hp σ i

/-- Both bounds are shared by all order laws with identical menu reports. -/
theorem rankMenuAtomBounds [Nonempty V] : RankMenuAtomBounds V := by
  intro p q hq reports σ
  have edges := (rankEdgeMass_eq_iff p q).mpr reports
  have vertices (A : Finset V) : rankVertexMass p A = rankVertexMass q A := by
    simp only [rankVertexMass, edges]
  refine ⟨?_, ?_⟩
  · simpa only [rankAtomLowerBound, edges, vertices] using rankAtomLowerBound_le q hq σ
  · simpa only [rankAtomUpperBound, edges] using rankAtom_le_rankAtomUpperBound q hq σ

end RankingsWithoutFrequencies.Foundations.Choice
