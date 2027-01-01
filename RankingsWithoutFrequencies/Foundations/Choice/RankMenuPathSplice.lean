module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuAtomBounds
import Mathlib.Tactic

@[expose] public section

/-! # Splicing two order paths at a common remaining set -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The remaining set just before deleting rank `k`. -/
abbrev rankCut (r : Equiv.Perm V) (k : V) : Finset V := rankLowerSet r (r.symm k)

@[simp] theorem mem_rankCut (r : Equiv.Perm V) (k a : V) : a ∈ rankCut r k ↔ r a ≤ k := by
  simp

private theorem rankCut_le_iff (r s : Equiv.Perm V) (k : V) (cut : rankCut r k = rankCut s k) (a : V) :
    r a ≤ k ↔ s a ≤ k := by
  rw [← mem_rankCut, cut, mem_rankCut]

/-- Combine the lower ranks of `r` with the upper ranks of `s`. Both orders
must have the same set of tokens at and below the cut. -/
def rankSplice (r s : Equiv.Perm V) (k : V) (cut : rankCut r k = rankCut s k) : Equiv.Perm V where
  toFun a := if r a ≤ k then r a else s a
  invFun t := if t ≤ k then r.symm t else s.symm t
  left_inv a := by
    by_cases h : r a ≤ k
    · simp [h]
    · have hs : ¬ s a ≤ k := fun hs => h ((rankCut_le_iff r s k cut a).2 hs)
      simp [h, hs]
  right_inv t := by
    by_cases h : t ≤ k
    · simp [h]
    · have hs : ¬ r (s.symm t) ≤ k := fun hr => h (by simpa using (rankCut_le_iff r s k cut _).1 hr)
      simp [h, hs]

@[simp] theorem rankSplice_apply (r s : Equiv.Perm V) (k : V) (cut : rankCut r k = rankCut s k) (a : V) :
    rankSplice r s k cut a = if r a ≤ k then r a else s a := rfl

@[simp] theorem rankSplice_symm_apply (r s : Equiv.Perm V) (k : V) (cut : rankCut r k = rankCut s k)
    (t : V) : (rankSplice r s k cut).symm t = if t ≤ k then r.symm t else s.symm t := rfl

/-- Each edge of the splice is the edge of its contributing side. -/
theorem rankLowerSet_rankSplice (r s : Equiv.Perm V) (k : V) (cut : rankCut r k = rankCut s k) (i : V) :
    rankLowerSet (rankSplice r s k cut) i = if r i ≤ k then rankLowerSet r i else rankLowerSet s i := by
  by_cases hi : r i ≤ k
  · rw [ite_eq_left hi]
    ext a
    simp only [mem_rankLowerSet, rankSplice_apply, ite_eq_left hi]
    by_cases ha : r a ≤ k
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      have sa : ¬ s a ≤ k := fun hs => ha ((rankCut_le_iff r s k cut a).2 hs)
      exact iff_of_false (fun h => sa (h.trans hi)) (fun h => ha (h.trans hi))
  · rw [ite_eq_right hi]
    ext a
    simp only [mem_rankLowerSet, rankSplice_apply, ite_eq_right hi]
    have si : k < s i := lt_of_not_ge (fun hs => hi ((rankCut_le_iff r s k cut i).2 hs))
    by_cases ha : r a ≤ k
    · rw [ite_eq_left ha]
      exact iff_of_true (ha.trans si.le) (((rankCut_le_iff r s k cut a).1 ha).trans si.le)
    · rw [ite_eq_right ha]

/-- A shared remaining set is encountered at the same rank in any order. -/
theorem rankCut_index_eq (r s : Equiv.Perm V) (k t : V) (cut : rankCut r k = rankCut s t) : k = t := by
  have count (a : Equiv.Perm V) (b : V) :
      (rankCut a b).card = (univ.filter fun j : V => j ≤ b).card := by
    rw [← card_map (s := rankCut a b) a.toEmbedding]
    apply congrArg card
    ext j
    simp only [mem_map, mem_rankCut, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hj => ⟨a.symm j, by simpa using hj, a.apply_symm_apply j⟩⟩
  have eq := congrArg card cut
  rw [count, count] at eq
  have smaller {a b : V} (h : a < b) :
      (univ.filter fun j : V => j ≤ a).card < (univ.filter fun j : V => j ≤ b).card := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans h.le⟩, ?_⟩
    intro H
    have hb : b ∈ univ.filter (fun j : V => j ≤ b) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    have ha : b ∈ univ.filter (fun j : V => j ≤ a) := H.symm ▸ hb
    exact (not_le_of_gt h) ((mem_filter.mp ha).2)
  exact le_antisymm (le_of_not_gt fun h => (ne_of_lt (smaller h)) eq.symm)
    (le_of_not_gt fun h => (ne_of_lt (smaller h)) eq)

/-- Hitting a target vertex and omitting its edge means deleting a different
token at that rank. -/
theorem rankPathExit_iff (r σ : Equiv.Perm V) (k : V) :
    ((∃ j, rankLowerSet r j = rankCut σ k) ∧ rankLowerSet r (σ.symm k) ≠ rankCut σ k) ↔
      rankCut r k = rankCut σ k ∧ r.symm k ≠ σ.symm k := by
  constructor
  · rintro ⟨⟨j, hj⟩, bad⟩
    have hk : r j = k := rankCut_index_eq r σ (r j) k (by simpa [rankCut] using hj)
    have hid : r.symm k = j := by rw [← hk, Equiv.symm_apply_apply]
    exact ⟨by simpa [rankCut, hid] using hj,
      fun he => bad (by simpa [rankCut, ← he, hid] using hj)⟩
  · rintro ⟨cut, ht⟩
    refine ⟨⟨r.symm k, cut⟩, fun he => ht (rankLowerSet_injective r (cut.trans he.symm))⟩

/-- The signed change that moves a common weight off both original orders and
onto the two possible splices. -/
noncomputable def rankSpliceLaw (p : Equiv.Perm V → ℝ) (r s : Equiv.Perm V) (k : V)
    (cut : rankCut r k = rankCut s k) (δ : ℝ) : Equiv.Perm V → ℝ := by
  classical
  exact fun t => p t - (if t = r then δ else 0) - (if t = s then δ else 0) +
    (if t = rankSplice r s k cut then δ else 0) + (if t = rankSplice s r k cut.symm then δ else 0)

/-- The re-pairing preserves total mass and is nonnegative whenever the same
amount can be removed from both distinct source orders. -/
theorem rankSpliceLaw_prob (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (r s : Equiv.Perm V)
    (different : r ≠ s) (k : V) (cut : rankCut r k = rankCut s k) (δ : ℝ)
    (positive : 0 ≤ δ) (hr : δ ≤ p r) (hs : δ ≤ p s) : IsProbVec (rankSpliceLaw p r s k cut δ) := by
  classical
  constructor
  · intro t
    have base : 0 ≤ p t - (if t = r then δ else 0) - (if t = s then δ else 0) := by
      by_cases tr : t = r
      · subst t
        simp [different, sub_nonneg.mpr hr]
      · by_cases ts : t = s
        · subst t
          simp [tr, sub_nonneg.mpr hs]
        · simp [tr, ts, hp.nonneg t]
    have added (z : Equiv.Perm V) : 0 ≤ (if t = z then δ else 0) := by
      split_ifs <;> simp [positive]
    exact add_nonneg (add_nonneg base (added _)) (added _)
  · simp [rankSpliceLaw, sum_add_distrib, sum_sub_distrib, hp.sum_eq_one]

/-- Two-path re-pairing preserves every edge total, including edges outside
both paths. -/
theorem rankSpliceLaw_rankEdgeMass (p : Equiv.Perm V → ℝ) (r s : Equiv.Perm V) (k : V)
    (cut : rankCut r k = rankCut s k) (δ : ℝ) (i : V) (A : Finset V) :
    rankEdgeMass (rankSpliceLaw p r s k cut δ) i A = rankEdgeMass p i A := by
  classical
  have expand (P : Prop) [Decidable P] (a b c d e : ℝ) :
      (if P then a - b - c + d + e else 0) = (if P then a else 0) - (if P then b else 0) -
        (if P then c else 0) + (if P then d else 0) + (if P then e else 0) := by
    split_ifs <;> simp
  have single (z : Equiv.Perm V) :
      (∑ x, if rankLowerSet x i = A then if x = z then δ else 0 else 0) =
        if rankLowerSet z i = A then δ else 0 := by
    rw [sum_eq_single z]
    · simp
    · intro x _ different
      simp [different]
    · simp
  simp only [rankEdgeMass, eventMass_def, Set.mem_ofPred_eq, rankSpliceLaw]
  simp_rw [expand, sum_add_distrib, sum_sub_distrib, single]
  rw [rankLowerSet_rankSplice, rankLowerSet_rankSplice]
  by_cases hi : r i ≤ k
  · simp [hi, (rankCut_le_iff r s k cut i).1 hi]
    ring
  · have hi' : ¬ s i ≤ k := fun h => hi ((rankCut_le_iff r s k cut i).2 h)
    simp [hi, hi']

end RankingsWithoutFrequencies.Foundations.Choice
