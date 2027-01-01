module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinAdaptiveStep
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinFixed

/-! # From individual decision trees to population recovery -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

open RankingsWithoutFrequencies.Foundations.Sequence

variable {w : X → I → Bool} {L : Finset I} {t k d : ℕ}
    {W : Set (Finset X)} {p : Lists L}

/-- A size cap at most t+1 or an exact size up to 2t. -/
def Sizes (W : Set (Finset X)) (k t : ℕ) : Prop :=
  ∀ A ∈ W, A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)

/-- Extend the current joint report without changing the class of
populations on which it is required to be correct. -/
theorem extend_one (ht : 512 ≤ t) (cap : k ≤ 2*t) (size : Sizes W k t)
    (haveList : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    (Y : Finset I) (batch : Y.card ≤ t) :
    Solves w W (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k)) t 14000 := by
  by_cases ne : W.Nonempty
  case neg => exact Solves.constant (∅, ∅) fun A ha => (ne ⟨A, ha⟩).elim
  obtain ⟨A, ha⟩ := ne
  have few := (haveList A ha).next_size (size A ha).1 cap
  obtain ⟨T, fit, ok⟩ := extend w t k L Y (p.1 ∪ p.2) ht cap batch few
  exact ⟨T, fit, fun B hb => ok B ⟨(size B hb).1, (haveList B hb).2.1⟩⟩

/-- All requests for one simultaneous step are fixed before either
batch is read. Only the intervening profile support is updated. -/
theorem extend_two (ht : 512 ≤ t) (cap : k ≤ 2*t) (size : Sizes W k t)
    (haveList : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    (Y : Finset I) (batch : Y.card ≤ 2*t) :
    Solves w W (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k)) t 28000 := by
  obtain ⟨U, sub, len⟩ := exists_subset_card_eq (min_le_right t Y.card)
  have first := extend_one ht cap size haveList U (len.le.trans (min_le_left _ _))
  have rest : (Y \ U).card ≤ t := by
    rw [card_sdiff_of_subset sub, len]
    omega
  refine follow first (fun _ h => h) (k := 14000) (by decide) ?_
  intro q
  have step := extend_one ht cap
    (W := {A | A ∈ W ∧ Covers (profiles w (L ∪ U) A) (tolerance t k) q})
    (fun A ha => size A ha.1) (fun _ ha => ha.2) (Y \ U) rest
  rw [union_assoc, union_comm U, sdiff_union_of_subset sub] at step
  exact step

/-- A common profile list with at most one unresolved word determines
the population at depth zero. Injectivity is only required on individuals
consistent with the already observed history. -/
theorem at_end {T : (↥L → Bool) → QueryTree I Bool X} (idn : Identifies w W L T 0)
    (size : Sizes W k t)
    (haveList : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p) :
    Solves w W (fun A out => out = A) t 0 := by
  have sub (A) (ha : A ∈ W) : (A : Set X) ⊆ possible W := fun _ hx => ⟨A, ha, hx⟩
  have unique (A) (ha : A ∈ W) : close k p = profiles w L A :=
    (haveList A ha).close_eq ((size A ha).2.imp_right fun count =>
      (card_image_iff.mpr (idn.injective.mono (sub A ha))).trans count)
  by_cases ne : W.Nonempty
  case neg => exact Solves.constant ∅ fun A ha => (ne ⟨A, ha⟩).elim
  obtain ⟨A, ha⟩ := ne
  refine Solves.constant A ?_
  intro B hb
  have inside : ((A ∪ B : Finset X) : Set X) ⊆ possible W :=
    fun _ hx => (mem_union.mp hx).elim (fun h => sub A ha h) (fun h => sub B hb h)
  exact (image_eq_image_iff_of_injOn (s := A ∪ B) (idn.injective.mono inside)
    subset_union_left subset_union_right).mp ((unique A ha).symm.trans (unique B hb))

/-- Each further individual step uses at most two report extensions,
irrespective of the number of paths in the individual continuation tree. -/
theorem simulate (ht : 512 ≤ t) (cap : k ≤ 2*t) (size : Sizes W k t)
    (haveList : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    {T : (↥L → Bool) → QueryTree I Bool X} (idn : Identifies w W L T d) :
    Solves w W (fun A out => out = A) t (28000*d) := by
  induction d generalizing W L with
  | zero => exact at_end idn size haveList
  | succ d ih =>
    by_cases ne : W.Nonempty
    case neg => exact Solves.constant ∅ fun A ha => (ne ⟨A, ha⟩).elim
    obtain ⟨A, ha⟩ := ne
    have few := ((haveList A ha).close_bound (size A ha).1).2
    have keep (x) (hx : x ∈ possible W) : code w L x ∈ close k p := by
      obtain ⟨B, hb, mem⟩ := hx
      exact ((haveList B hb).close_bound (size B hb).1).1 (mem_image_of_mem _ mem)
    obtain ⟨Y, batch, R, next⟩ := advance_all idn (close k p) few keep
    have plans := extend_two ht cap size haveList Y (batch.trans cap)
    refine follow plans (fun _ h => h) (k := 28000*d) (by omega) ?_
    intro q
    refine ih (p := q) (T := R) (fun B hb => size B hb.1) (fun _ h => h.2) ?_
    rintro x ⟨B, hb, mem⟩
    exact next x ⟨B, hb.1, mem⟩

end WeakJoin

open WeakJoin

/-- Read shared coordinates in batches, then simulate each subsequent
binary decision for all the possible profiles at once. -/
theorem weakJoinAdaptive {X I : Type*} : WeakJoinAdaptive X I := by
  intro w t k n d L T ht cap len trees
  have prefixPlan := fixed_profiles w ht cap len
  refine follow prefixPlan (fun _ h => h.1) (k := 28000*d) (le_refl _) ?_
  intro p
  refine simulate ht cap (p := p) (T := T) (d := d)
    (fun _ h => h.1) (fun _ h => h.2) (fun x _ => trees x)

/-- Simultaneous simulation of individual ranking procedures. -/
theorem greedyRankJoinAdaptive {V : Type*} [LinearOrder V] : GreedyRankJoinAdaptive V :=
  weakJoinAdaptive rankComparisonBit

end RankingsWithoutFrequencies.Foundations.Choice
