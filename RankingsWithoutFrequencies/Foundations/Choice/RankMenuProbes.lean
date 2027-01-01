module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbeStatement
public import Mathlib.Order.Preorder.Finite
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V]

/-- The selector is a maximum for the supplied order. -/
theorem rankMenuChoice_wins (r : Equiv.Perm V) (S : RankMenu V) :
    WeakWinnerOn (S.1 : Set V) (fun i => r i) (rankMenuChoice r S) := by
  let m := (S.1.image r).max' (S.2.image r)
  have member : m ∈ S.1.image r := max'_mem _ _
  change r.symm m ∈ S.1 ∧ ∀ j ∈ S.1, r j ≤ r (r.symm m)
  constructor
  · obtain ⟨i, hi, value⟩ := mem_image.mp member
    rw [← value, Equiv.symm_apply_apply]
    exact hi
  · intro j hj
    rw [Equiv.apply_symm_apply]
    exact le_max' _ _ (mem_image_of_mem _ hj)

/-- Distinct ranks make the menu winner unique. -/
theorem rankMenuChoice_eq_of_wins (r : Equiv.Perm V) (S : RankMenu V) {a : V}
    (h : WeakWinnerOn (S.1 : Set V) (fun i => r i) a) : rankMenuChoice r S = a := by
  have w := rankMenuChoice_wins r S
  exact r.injective (le_antisymm (h.2 _ w.1) (w.2 _ h.1))

/-- The reply to a pair menu gives its order comparison. -/
theorem rankMenuChoice_pair_eq_right_iff (r : Equiv.Perm V) (a b : V) :
    rankMenuChoice r (rankPairMenu a b) = b ↔ r a ≤ r b := by
  constructor
  · intro h
    have wins := rankMenuChoice_wins r (rankPairMenu a b)
    rw [h] at wins
    exact wins.2 a (by simp [rankPairMenu])
  · intro hab
    apply rankMenuChoice_eq_of_wins
    refine ⟨by simp [rankPairMenu], fun k hk => ?_⟩
    rcases (show k = a ∨ k = b by simpa [rankPairMenu] using hk) with rfl | rfl
    · exact hab
    · exact le_rfl

/-- Comparing all pairs identifies a finite order permutation. -/
theorem rank_eq_of_comparisons [Finite V] (r s : Equiv.Perm V)
    (same : ∀ x y, r x ≤ r y ↔ s x ≤ s y) : r = s := by
  have inc : StrictMono (fun i => s (r.symm i)) := by
    intro a b h
    apply lt_of_not_ge
    intro reverse
    exact (not_le_of_gt h) (by
      simpa only [Equiv.apply_symm_apply] using (same (r.symm b) (r.symm a)).mpr reverse)
  ext x
  exact (show s (r.symm (r x)) = r x from inc.apply_eq).symm.trans (by simp)

/-- On all pair menus, equality of the replies determines equality of the
score order. -/
theorem rank_eq_of_pair_observations [Finite V] (r s : Equiv.Perm V)
    (same : ∀ a b, a ≠ b → rankMenuChoice r (rankPairMenu a b) =
      rankMenuChoice s (rankPairMenu a b)) : r = s := by
  apply rank_eq_of_comparisons
  intro a b
  by_cases h : a = b
  · subst b
    simp
  · rw [← rankMenuChoice_pair_eq_right_iff, ← rankMenuChoice_pair_eq_right_iff, same a b h]

variable {n : ℕ}

/-- An adjacent rank swap leaves a menu winner unchanged if the menu does
not contain both swapped tokens with the higher one as winner. -/
theorem rankMenuChoice_adjacent_swap (r : Equiv.Perm (Fin (n + 1)))
    (a b : Fin (n + 1)) (adjacent : (r a).val = (r b).val + 1)
    (S : RankMenu (Fin (n + 1))) (skip : ¬(rankMenuChoice r S = a ∧ b ∈ S.1)) :
    rankMenuChoice (r * Equiv.swap a b) S = rankMenuChoice r S := by
  let w := rankMenuChoice r S
  have old := rankMenuChoice_wins r S
  have ab : a ≠ b := by
    intro eq
    subst b
    omega
  have above : r b < r a := by change (r b).val < (r a).val; omega
  have fixed (x : Fin (n + 1)) (xa : x ≠ a) (xb : x ≠ b) :
      (r * Equiv.swap a b) x = r x :=
    congrArg r (Equiv.swap_apply_of_ne_of_ne xa xb)
  have sendsA : (r * Equiv.swap a b) a = r b := congrArg r (Equiv.swap_apply_left a b)
  have sendsB : (r * Equiv.swap a b) b = r a := congrArg r (Equiv.swap_apply_right a b)
  apply rankMenuChoice_eq_of_wins
  refine ⟨old.1, ?_⟩
  intro j hj
  change (r * Equiv.swap a b) j ≤ (r * Equiv.swap a b) w
  have maximal : r j ≤ r w := old.2 j hj
  by_cases wa : w = a
  · have noB : b ∉ S.1 := fun h => skip ⟨wa, h⟩
    have jb : j ≠ b := fun h => noB (h ▸ hj)
    by_cases ja : j = a
    · rw [ja, wa]
    · rw [wa, fixed j ja jb, sendsA]
      have less : r j < r a := lt_of_le_of_ne (wa ▸ maximal) (fun e => ja (r.injective e))
      change (r j).val ≤ (r b).val
      have below : (r j).val < (r a).val := less
      omega
  · by_cases wb : w = b
    · by_cases jb : j = b
      · rw [jb, wb]
      · have ja : j ≠ a := by
          intro h
          exact (not_le_of_gt above) (h ▸ (wb ▸ maximal))
        rw [wb, fixed j ja jb, sendsB]
        exact (wb ▸ maximal).trans above.le
    · rw [fixed w wa wb]
      by_cases ja : j = a
      · rw [ja, sendsA]
        exact above.le.trans (ja ▸ maximal)
      · by_cases jb : j = b
        · rw [jb, sendsB]
          have less : r b < r w := lt_of_le_of_ne (jb ▸ maximal) (fun e => wb (r.injective e.symm))
          change (r a).val ≤ (r w).val
          have below : (r b).val < (r w).val := less
          omega
        · rw [fixed j ja jb]
          exact maximal

/-- Swapping different alternative labels changes the rank assignment. -/
theorem rank_ne_swap (r : Equiv.Perm V) {a b : V} (distinct : a ≠ b) :
    r ≠ r * Equiv.swap a b := by
  intro h
  have value := congrArg (fun q : Equiv.Perm V => q a) h
  exact distinct (r.injective (by simpa [Equiv.Perm.mul_apply] using value))

private theorem bottom_two_exists (a b : Fin (n + 2)) (different : a ≠ b) :
    ∃ r : Equiv.Perm (Fin (n + 2)), r a = 1 ∧ r b = 0 := by
  let toZero := Equiv.swap b (0 : Fin (n + 2))
  have bzero : toZero b = 0 := Equiv.swap_apply_left _ _
  have anozero : toZero a ≠ 0 := fun h => different (toZero.injective (h.trans bzero.symm))
  let toOne := Equiv.swap (toZero a) (1 : Fin (n + 2))
  refine ⟨toOne * toZero, Equiv.swap_apply_left _ _, ?_⟩
  change toOne (toZero b) = 0
  rw [bzero]
  exact Equiv.swap_apply_of_ne_of_ne anozero.symm (by simp)

private theorem bottom_pair_only (r : Equiv.Perm (Fin (n + 2))) {a b : Fin (n + 2)}
    (ra : r a = 1) (rb : r b = 0) (S : RankMenu (Fin (n + 2)))
    (captures : rankMenuChoice r S = a ∧ b ∈ S.1) :
    S = rankPairMenu a b := by
  apply Subtype.ext
  ext j
  change j ∈ S.1 ↔ j ∈ ({a, b} : Finset (Fin (n + 2)))
  have wins := rankMenuChoice_wins r S
  rw [captures.1] at wins
  constructor
  · intro hj
    by_cases ja : j = a
    · simp [ja]
    · by_cases jb : j = b
      · simp [jb]
      · have bound := wins.2 _ hj
        have na : r j ≠ 1 := fun e => ja (r.injective (e.trans ra.symm))
        have nb : r j ≠ 0 := fun e => jb (r.injective (e.trans rb.symm))
        have ha : (r j).val ≠ 1 := fun e => na (Fin.ext e)
        have hb : (r j).val ≠ 0 := fun e => nb (Fin.ext e)
        have hl : (r j).val ≤ 1 := by
          change r j ≤ r a at bound
          rw [ra] at bound
          exact bound
        omega
  · intro member
    rcases (show j = a ∨ j = b by simpa using member) with rfl | rfl
    · exact wins.1
    · exact captures.2

/-- Each exact pair is necessary for fixed probes, even when the other
menus can be arbitrarily large. -/
theorem rankFixedMenuCriterion (n : ℕ) : RankFixedMenuCriterion n := by
  cases n with
  | zero =>
    intro family
    constructor
    · intro _ a b distinct
      exact (distinct ((Fin.eq_zero a).trans (Fin.eq_zero b).symm)).elim
    · intro _ r s _
      apply Equiv.ext
      intro i
      exact (Fin.eq_zero (r i)).trans (Fin.eq_zero (s i)).symm
  | succ n =>
    intro family
    constructor
    · intro identifies a b different
      by_contra missing
      obtain ⟨r, ra, rb⟩ := bottom_two_exists a b different
      have adjacent : (r a).val = (r b).val + 1 := by rw [ra, rb]; rfl
      have same (S : RankMenu (Fin (n + 2))) (member : S ∈ family) :
          rankMenuChoice r S = rankMenuChoice (r * Equiv.swap a b) S := by
        symm
        apply rankMenuChoice_adjacent_swap r a b adjacent S
        intro captures
        exact missing (bottom_pair_only r ra rb S captures ▸ member)
      exact rank_ne_swap r different (identifies _ _ same)
    · intro pairs r s same
      exact rank_eq_of_pair_observations r s (fun a b neq => same _ (pairs a b neq))

/-- The exact fixed menu budget is the number of unordered pairs. -/
theorem rankFixedMenuBudget (n : ℕ) : RankFixedMenuBudget n := by
  let raw := (univ : Finset (Fin (n + 1))).powersetCard 2
  have rawCard : raw.card = (n + 1).choose 2 := by simp [raw, card_powersetCard]
  constructor
  · intro family identifies
    rw [← rawCard, ← card_image_of_injective family Subtype.val_injective]
    apply card_le_card
    intro S hs
    have two := (mem_powersetCard.mp hs).2
    obtain ⟨a, b, distinct, rfl⟩ := card_eq_two.mp two
    exact mem_image.mpr ⟨rankPairMenu a b, (rankFixedMenuCriterion n family).1 identifies a b distinct, rfl⟩
  · let toMenu : {S // S ∈ raw} ↪ RankMenu (Fin (n + 1)) :=
      ⟨fun S => ⟨S.1, card_pos.mp (by rw [(mem_powersetCard.mp S.2).2]; omega)⟩,
        fun X Y same => by
          apply Subtype.ext
          exact congrArg (fun M : RankMenu (Fin (n + 1)) => M.val) same⟩
    let family := raw.attach.map toMenu
    refine ⟨family, (rankFixedMenuCriterion n family).2 ?_, ?_⟩
    · intro a b distinct
      have inRaw : ({a, b} : Finset (Fin (n + 1))) ∈ raw :=
        mem_powersetCard.mpr ⟨subset_univ _, card_eq_two.mpr ⟨a, b, distinct, rfl⟩⟩
      exact mem_map.mpr ⟨⟨{a, b}, inRaw⟩, mem_attach _ _, rfl⟩
    · simpa [family] using rawCard

end RankingsWithoutFrequencies.Foundations.Choice
