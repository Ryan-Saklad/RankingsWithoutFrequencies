module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifySupportStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentify
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParity
import Mathlib.Tactic

@[expose] public section

/-! # One-sided support identification from joint menu winners

The sparse permutation comparison problem is studied by Mao and Wu,
*Learning Mixtures of Permutations*, Theorem 2.6. We split any nonzero signed
difference at an identifying menu, keeping track of each strict sign separately.
This gives a uniqueness statement without any support cap on the rival.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {p q : Equiv.Perm V → ℝ} {d : ℕ}

/-- A cell of equal total mass on which the laws differ contains a strict increase. -/
private theorem cell_increase {X : Type*} [Fintype X] {u v : X → ℝ} {A : Set X}
    (mass : eventMass u A = eventMass v A) (diff : ∃ x ∈ A, u x ≠ v x) :
    ∃ x ∈ A, u x < v x := by
  by_contra! bad
  rw [eventMass_eq_sum_filter, eventMass_eq_sum_filter] at mass
  have vanish : (∑ x ∈ univ.filter (· ∈ A), (u x - v x)) = 0 := by
    rw [sum_sub_distrib, mass, sub_self]
  obtain ⟨x,mem,ne⟩ := diff
  apply ne
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun y hy => sub_nonneg.mpr (bad y (mem_filter.mp hy).2))).mp vanish x
      (mem_filter.mpr ⟨mem_univ x,mem⟩))

/-- For any family separating individual rankings, agreeing on all d-fold
reports from that family forces at least 2^d strict increases or equality. -/
theorem FixedRankMenusIdentify.many_increases {M : Finset (RankMenu V)}
    (separates : FixedRankMenusIdentify M)
    (reports : ∀ a : Finset (RankMenu V × V), a.card ≤ d →
      (∀ S i, (S,i) ∈ a → S ∈ M) →
        eventMass p (simultaneousRankWinners ↑a) = eventMass q (simultaneousRankWinners ↑a))
    (diff : p ≠ q) : 2^d ≤ (univ.filter fun r => p r < q r).card := by
  let cell (a : Finset (RankMenu V × V)) := simultaneousRankWinners (V := V) ↑a
  let inc (a : Finset (RankMenu V × V)) :=
    univ.filter (fun r => r ∈ cell a ∧ p r < q r)
  have split (t : ℕ) : ∀ a : Finset (RankMenu V × V), a.card + t ≤ d →
      (∀ S i, (S,i) ∈ a → S ∈ M) →
      (∃ r ∈ cell a, p r ≠ q r) → 2^t ≤ (inc a).card := by
    induction t with
    | zero =>
      intro a size menus live
      obtain ⟨x,hx,lt⟩ := cell_increase (reports a (by omega) menus) live
      rw [pow_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x,hx,lt⟩⟩
    | succ t ih =>
      intro a size menus live
      have mass := reports a (by omega) menus
      obtain ⟨x,hx,lt⟩ := cell_increase mass live
      obtain ⟨y,hy,gt⟩ := cell_increase mass.symm ⟨x,hx,lt.ne'⟩
      obtain ⟨S,hS,different⟩ :
          ∃ S ∈ M, rankMenuChoice x S ≠ rankMenuChoice y S := by
        by_contra! impossible
        have eq := separates x y impossible
        exact lt.not_ge (eq.symm ▸ gt.le)
      let ask (r : Equiv.Perm V) := insert (S,rankMenuChoice r S) a
      have child (r) (mem : r ∈ cell a) (ne : p r ≠ q r) : 2^t ≤ (inc (ask r)).card := by
        apply ih
        · have h : (ask r).card ≤ a.card + 1 := card_insert_le _ _
          omega
        · intro T i hi
          rcases mem_insert.mp hi with h|h
          · cases h
            exact hS
          · exact menus T i h
        · refine ⟨r, ?_, ne⟩
          intro T i hi
          rcases mem_insert.mp hi with h|h
          · cases h
            rfl
          · exact mem T i h
      have parent (r z) (hz : z ∈ inc (ask r)) :
          z ∈ inc a ∧ rankMenuChoice z S = rankMenuChoice r S := by
        obtain ⟨_,hz,up⟩ := mem_filter.mp hz
        refine ⟨mem_filter.mpr ⟨mem_univ z, ?_, up⟩, hz S _ (mem_insert_self _ _)⟩
        exact fun T i h => hz T i (mem_insert_of_mem h)
      have dis : Disjoint (inc (ask x)) (inc (ask y)) := by
        apply disjoint_left.mpr
        intro z zx zy
        exact different ((parent x z zx).2.symm.trans (parent y z zy).2)
      calc
        2^(t+1) = 2^t + 2^t := by rw [pow_succ, Nat.mul_two]
        _ ≤ (inc (ask x)).card + (inc (ask y)).card :=
          Nat.add_le_add (child x hx lt.ne) (child y hy gt.ne')
        _ = (inc (ask x) ∪ inc (ask y)).card := (card_union_of_disjoint dis).symm
        _ ≤ (inc a).card := card_le_card (union_subset
          (fun z hz => (parent x z hz).1) (fun z hz => (parent y z hz).1))
  obtain ⟨r,ne⟩ := Function.ne_iff.mp diff
  have h := split d ∅ (by simp) (by simp) ⟨r, by simp [cell], ne⟩
  simpa [inc,cell] using h

/-- Separate counts for positive and negative atoms of the signed difference. -/
theorem greedyRankIdentifySupport : GreedyRankIdentifySupport V := by
  intro d p q reports ne
  have allMenus : FixedRankMenusIdentify (univ : Finset (RankMenu V)) :=
    fun r s same => rank_eq_of_pair_observations r s (fun i j _ => same _ (mem_univ _))
  exact ⟨allMenus.many_increases (fun a ha _ => (reports a ha).symm) ne.symm,
    allMenus.many_increases (fun a ha _ => reports a ha) ne⟩

/-- Only the reference support needs to be small. -/
theorem greedyRankIdentifySparse : GreedyRankIdentifySparse V := by
  intro d p q reports nn small
  by_contra ne
  apply small.not_ge
  refine (greedyRankIdentifySupport d p q reports ne).1.trans (card_le_card ?_)
  intro r hr
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (nn r) (mem_filter.mp hr).2⟩

private theorem card_of_equal_atoms {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbVec p) (atom : ∀ x, 0 < p x → p x = ((2:ℝ)^d)⁻¹) :
    (univ.filter fun x => 0 < p x).card = 2^d := by
  let S := univ.filter fun x => 0 < p x
  have total : (∑ x ∈ S, p x) = 1 := by
    rw [← hp.2]
    exact sum_subset (subset_univ _) fun x hx h =>
      le_antisymm (not_lt.mp (fun pos => h (mem_filter.mpr ⟨hx,pos⟩))) (hp.1 x)
  have one : (S.card : ℝ) * ((2:ℝ)^d)⁻¹ = 1 := by
    rw [← total]
    calc
      _ = ∑ _x ∈ S, ((2:ℝ)^d)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ S, p x := sum_congr rfl fun i hi => (atom i (mem_filter.mp hi).2).symm
  rw [← div_eq_mul_inv, div_eq_iff (by positivity), one_mul] at one
  change S.card = _
  exact_mod_cast one

/-- The threshold for identification under a one-sided support cap is attained
by the binary priority blocks, including extremality from half the order. -/
theorem greedyRankIdentifySupportSharp : GreedyRankIdentifySupportSharp := by
  open RankPairParity in
    intro d
    let I := Fin (d+1)
    have size : Fintype.card I = d+1 := Fintype.card_fin _
    have shared : SameRankReports d (law true : RankPanel.Cube.Ballot I → ℝ) (law false) :=
      law_reports (by omega)
    refine ⟨law true, law false, law_prob true, law_prob false, shared, law_gap,
      card_of_equal_atoms (law_prob true) (law_atom size true),
      card_of_equal_atoms (law_prob false) (law_atom size false), ?_⟩
    intro k upper lower
    have small : SameRankReports k (law true : RankPanel.Cube.Ballot I → ℝ) (law false) :=
      fun a ha => shared a (ha.trans upper)
    constructor
    · exact (law_face true).extreme (size.le.trans (Nat.succ_le_succ lower)) (law_prob true)
    · rw [small.fits_eq]
      exact (law_face false).extreme (size.le.trans (Nat.succ_le_succ lower)) (law_prob false)

end RankingsWithoutFrequencies.Foundations.Choice
