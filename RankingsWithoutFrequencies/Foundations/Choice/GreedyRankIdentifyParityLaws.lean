module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParityFaces
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelCubeSigns
import RankingsWithoutFrequencies.Foundations.Probability.PushSupport
import Mathlib.Tactic

@[expose] public section

/-! # Uniform parity laws in binary priority blocks

The disjoint-pair parity construction for permutation mixtures is also used by
Mao and Wu, *Learning Mixtures of Permutations*, Theorem 2.6(b), (20)–(21). A whole menu
in the block construction reads at most one orientation, so the cancellation
applies to arbitrary menus.
-/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPairParity

open Finset RankPanel.Cube RankBlocks
open RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {I : Type*} [Fintype I]

section Words

variable [DecidableEq I]

/-- The uniform binary word conditional on the product of its signs. -/
def half (b : Bool) (x : I → Bool) : ℝ :=
  if signs univ x = boolSign b then 2 * uniformVec (I → Bool) x else 0

private theorem half_add (x : I → Bool) :
    half true x + half false x = 2 * uniformVec (I → Bool) x := by
  rcases sq_eq_one_iff.mp (signs_sq univ x) with h|h <;> norm_num [half,h]

theorem half_nonneg (b : Bool) (x : I → Bool) : 0 ≤ half b x := by
  unfold half
  split
  · exact mul_nonneg (by norm_num) (uniformVec_pos _).le
  · exact le_rfl

private theorem signs_toggle (j : I) (x : I → Bool) :
    signs univ (toggle j x) = -signs univ x := by
  have split (w : I → Bool) : signs univ w = boolSign (w j) * character j w :=
    (mul_prod_erase _ (fun i => (boolSign (w i) : ℝ)) (mem_univ j)).symm
  rw [split, split, toggle_self, boolSign_not, neg_mul, character_toggle_same]

/-- An event missing even one orientation bit has identical probability
in the two parity classes. -/
theorem half_blind (j : I) (A : Set (I → Bool))
    (inv : ∀ x, toggle j x ∈ A ↔ x ∈ A) : eventMass (half true) A = eventMass (half false) A := by
  let e : Equiv.Perm (I → Bool) := ⟨toggle j, toggle j,
    fun x => toggle_toggle x j, fun x => toggle_toggle x j⟩
  rw [eventMass_def, eventMass_def]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change (if x ∈ A then half true x else 0) = if toggle j x ∈ A then half false (toggle j x) else 0
  simp only [inv, half, signs_toggle, boolSign_true, boolSign_false, neg_inj, uniformVec_apply]
  by_cases h : signs univ x = 1 <;> simp [h]

theorem half_prob [Nonempty I] (b : Bool) : IsProbVec (half b : (I → Bool) → ℝ) := by
  inhabit I
  have eq := half_blind (default : I) Set.univ (fun _ => by simp)
  rw [eventMass_univ, eventMass_univ] at eq
  have both : (∑ x : I → Bool, half true x) + (∑ x : I → Bool, half false x) = 2 := by
    rw [← sum_add_distrib]
    simp only [half_add, ← mul_sum, isProbVec_uniformVec.sum_eq_one, mul_one]
  exact ⟨half_nonneg b, by cases b <;> linarith⟩

end Words

variable [LinearOrder I]

/-- Give every block its selected favorite and keep the blocks in priority order. -/
def law (b : Bool) : Ballot I → ℝ := pushMass promote (half b)

theorem law_prob [Nonempty I] (b : Bool) : IsProbVec (law b : Ballot I → ℝ) :=
  ⟨pushMass_nonneg promote (half_nonneg b), by rw [law, pushMass_sum]; exact (half_prob b).2⟩

theorem recover (x : I → Bool) : answers (promote x) = x := by
  funext i
  simp [answers]

theorem law_face (b : Bool) : OnParity (boolSign b) (law b : Ballot I → ℝ) := by
  intro r pos
  obtain ⟨x,hx,rfl⟩ := (pushMass_apply_pos_iff (half_nonneg b) promote r).mp pos
  have tag : signs univ x = boolSign b := by
    by_contra h
    simp [half,h] at hx
  rw [recover]
  exact ⟨rfl,tag⟩

theorem law_reports {k : ℕ} (small : k < Fintype.card I) :
    SameRankReports k (law true : Ballot I → ℝ) (law false) := by
  intro req budget
  choose block hblock using (winner_depends_on_one_block (A := I) (L := Bool))
  let used := req.image (fun t => block t.1)
  obtain ⟨j,hj⟩ : ∃ j : I, j ∉ used := by
    by_contra! cover
    have full : univ ⊆ used := fun i _ => cover i
    have size : Fintype.card I ≤ k := by
      rw [← card_univ]
      exact (card_le_card full).trans (card_image_le.trans budget)
    exact small.not_ge size
  rw [law, law, eventMass_pushMass, eventMass_pushMass]
  apply half_blind j
  intro x
  have keep (S : RankMenu (I ×ₗ Bool)) (v : I ×ₗ Bool) (h : (S,v) ∈ req) :
      rankMenuChoice (promote (toggle j x)) S = rankMenuChoice (promote x) S := by
    have distinct : block S ≠ j := by
      intro eq
      exact hj (mem_image.mpr ⟨(S,v),h,eq⟩)
    exact hblock S _ _ (toggle_ne distinct x)
  exact ⟨fun h S v mem => (keep S v mem).symm.trans (h S v mem),
    fun h S v mem => (keep S v mem).trans (h S v mem)⟩

theorem law_atom {k : ℕ} (size : Fintype.card I = k+1) (b : Bool)
    (r : Ballot I) (pos : 0 < law b r) : law b r = ((2:ℝ)^k)⁻¹ := by
  obtain ⟨x,hx,rfl⟩ := (pushMass_apply_pos_iff (half_nonneg b) promote r).mp pos
  have tag : signs univ x = boolSign b := by
    by_contra h
    simp [half,h] at hx
  rw [law, pushMass, Fintype.sum_eq_single x]
  · simp only [ite_true, half, tag, uniformVec_apply, Fintype.card_fun, Fintype.card_bool,
      size, pow_succ]
    field_simp
    push_cast
    ring
  · intro y ne
    have diff : promote y ≠ promote x := fun eq =>
      ne (by simpa only [recover] using congrArg answers eq)
    rw [ite_eq_right diff]

/-- The supports of the block parity laws are disjoint. -/
theorem law_gap [Nonempty I] : totalVariation (law true : Ballot I → ℝ) (law false) = 1 := by
  have hp := law_prob (I := I) true
  have hq := law_prob (I := I) false
  have atom (r : Ballot I) : |law true r - law false r| = law true r + law false r := by
    rcases (hp.1 r).eq_or_lt with h|h
    · rw [← h, zero_sub, abs_neg, abs_of_nonneg (hq.1 r), zero_add]
    have vanish : law false r = 0 := by
      rcases (hq.1 r).eq_or_lt with e|e
      · exact e.symm
      have clash := ((law_face true r h).2).symm.trans (law_face false r e).2
      norm_num at clash
    rw [vanish, sub_zero, abs_of_pos h, add_zero]
  simp only [totalVariation, atom, sum_add_distrib, hp.2, hq.2]
  norm_num

end RankingsWithoutFrequencies.Foundations.Choice.RankPairParity

end
