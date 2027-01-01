module

public import Mathlib.Order.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith

/-!
# Winner predicates

Which alternative a score vector `s : ι → β` selects, as propositions:

* `StrictWinner s i`: `i` scores strictly above every other alternative;
* `WeakWinner s i`: `i` attains the maximum score (ties allowed);
* `MarginWinner s b i`: `i` beats every other alternative by more than `b`;
* `TieBreakWinner s i`: `i` attains the maximum and strictly beats every alternative
  with a smaller index, i.e. the maximiser under the lowest-index tie-break;
* `StrictWinnerOn S s i`, `WeakWinnerOn S s i`: the same on a menu `S`, so `i ∈ S` and
  only alternatives in `S` compete;
* `StrictTop s S`, `WeakTop s S`: every member of the set `S` scores strictly
  (respectively weakly) above every non-member, the top-k selections.

The implications are
`MarginWinner s b i (0 ≤ b) → StrictWinner s i → TieBreakWinner s i → WeakWinner s i`,
strict and tie-break winners are unique, and a singleton top set is a winner.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

variable {ι β : Type*}

section Preorder

variable [Preorder β]

/-- `i` scores strictly above every other alternative. -/
def StrictWinner (s : ι → β) (i : ι) : Prop := ∀ j, j ≠ i → s j < s i

/-- `i` attains the maximum score; ties are allowed. -/
def WeakWinner (s : ι → β) (i : ι) : Prop := ∀ j, s j ≤ s i

/-- `i` attains the maximum score and strictly beats every alternative with a smaller
index: the maximiser selected by the lowest-index tie-break. -/
def TieBreakWinner [LT ι] (s : ι → β) (i : ι) : Prop :=
  (∀ j, s j ≤ s i) ∧ ∀ j, j < i → s j < s i

/-- `i` is on the menu `S` and scores strictly above every other alternative on `S`. -/
def StrictWinnerOn (S : Set ι) (s : ι → β) (i : ι) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, j ≠ i → s j < s i

/-- `i` is on the menu `S` and attains the maximum score over `S`. -/
def WeakWinnerOn (S : Set ι) (s : ι → β) (i : ι) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, s j ≤ s i

/-- Every member of `S` scores strictly above every non-member. -/
def StrictTop (s : ι → β) (S : Finset ι) : Prop := ∀ i ∈ S, ∀ j ∉ S, s j < s i

/-- Every member of `S` scores at least as high as every non-member. -/
def WeakTop (s : ι → β) (S : Finset ι) : Prop := ∀ i ∈ S, ∀ j ∉ S, s j ≤ s i

theorem StrictWinner.weakWinner {s : ι → β} {i : ι} (h : StrictWinner s i) : WeakWinner s i := by
  intro j
  by_cases hj : j = i
  · rw [hj]
  · exact (h j hj).le

theorem StrictWinner.unique {s : ι → β} {i j : ι} (hi : StrictWinner s i) (hj : StrictWinner s j) :
    i = j := by
  by_contra ne
  exact lt_asymm (hi j (Ne.symm ne)) (hj i ne)

theorem StrictWinner.not_weakWinner {s : ι → β} {i j : ι} (hi : StrictWinner s i) (ne : j ≠ i) :
    ¬ WeakWinner s j :=
  fun hj => not_le_of_gt (hi j ne) (hj i)

/-- A strict winner is the only weak winner. -/
theorem StrictWinner.weakWinner_iff {s : ι → β} {i : ι} (hi : StrictWinner s i) (j : ι) :
    WeakWinner s j ↔ j = i :=
  ⟨fun hj => by_contra fun ne => hi.not_weakWinner ne hj, fun e => e ▸ hi.weakWinner⟩

theorem StrictWinner.tieBreakWinner [Preorder ι] {s : ι → β} {i : ι} (h : StrictWinner s i) :
    TieBreakWinner s i :=
  ⟨h.weakWinner, fun j lt => h j (ne_of_lt lt)⟩

theorem TieBreakWinner.weakWinner [LT ι] {s : ι → β} {i : ι} (h : TieBreakWinner s i) :
    WeakWinner s i :=
  h.1

theorem strictWinner_univ {s : ι → β} {i : ι} :
    StrictWinnerOn Set.univ s i ↔ StrictWinner s i :=
  ⟨fun h j ne => h.2 j trivial ne, fun h => ⟨trivial, fun j _ ne => h j ne⟩⟩

theorem weakWinner_univ {s : ι → β} {i : ι} :
    WeakWinnerOn Set.univ s i ↔ WeakWinner s i :=
  ⟨fun h j => h.2 j trivial, fun h => ⟨trivial, fun j _ => h j⟩⟩

theorem StrictWinnerOn.weakWinnerOn {S : Set ι} {s : ι → β} {i : ι} (h : StrictWinnerOn S s i) :
    WeakWinnerOn S s i := by
  refine ⟨h.1, fun j hj => ?_⟩
  by_cases e : j = i
  · rw [e]
  · exact (h.2 j hj e).le

theorem StrictWinnerOn.unique {S : Set ι} {s : ι → β} {i j : ι} (hi : StrictWinnerOn S s i)
    (hj : StrictWinnerOn S s j) : i = j := by
  by_contra ne
  exact lt_asymm (hi.2 j hj.1 (Ne.symm ne)) (hj.2 i hi.1 ne)

theorem StrictWinnerOn.mono {S T : Set ι} {s : ι → β} {i : ι} (h : StrictWinnerOn S s i)
    (sub : T ⊆ S) (mem : i ∈ T) : StrictWinnerOn T s i :=
  ⟨mem, fun j hj => h.2 j (sub hj)⟩

theorem StrictTop.weakTop {s : ι → β} {S : Finset ι} (h : StrictTop s S) : WeakTop s S :=
  fun i hi j hj => (h i hi j hj).le

theorem strictTop_singleton {s : ι → β} {i : ι} : StrictTop s {i} ↔ StrictWinner s i := by
  simp [StrictTop, StrictWinner]

theorem weakTop_singleton {s : ι → β} {i : ι} : WeakTop s {i} ↔ WeakWinner s i := by
  constructor
  · intro h j
    by_cases e : j = i
    · rw [e]
    · exact h i (Finset.mem_singleton_self i) j (by simpa using e)
  · intro h k hk j _
    rw [Finset.mem_singleton.mp hk]
    exact h j

/-- Members of a strict top set beat members of any weak top set they are not in, so a
strict top set is contained in every weak top set of at least its size. -/
theorem StrictTop.subset_of_weakTop {s : ι → β} {S T : Finset ι} (a : StrictTop s S)
    (b : WeakTop s T) (card : S.card ≤ T.card) : S ⊆ T := by
  classical
  intro i hi
  by_contra hiT
  have : ¬ T ⊆ S := by
    intro sub
    have := Finset.eq_of_subset_of_card_le sub card
    exact hiT (this ▸ hi)
  obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp this
  exact not_le_of_gt (a i hi j hjS) (b j hjT i hiT)

end Preorder

section Linear

variable [LinearOrder β]

theorem TieBreakWinner.unique [LinearOrder ι] {s : ι → β} {i j : ι} (hi : TieBreakWinner s i)
    (hj : TieBreakWinner s j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact absurd (hi.1 j) (not_le_of_gt (hj.2 i lt))
  · exact eq
  · exact absurd (hj.1 i) (not_le_of_gt (hi.2 j gt))

/-- Over a linear order a tie-break winner beats every later alternative weakly and every
earlier one strictly; this is the `if`-form of the predicate. -/
theorem tieBreakWinner_iff_ite [LinearOrder ι] {s : ι → β} {i : ι} :
    TieBreakWinner s i ↔ ∀ j, if j < i then s j < s i else s j ≤ s i := by
  constructor
  · intro h j
    split
    · exact h.2 j ‹_›
    · exact h.1 j
  · intro h
    refine ⟨fun j => ?_, fun j lt => by simpa [lt] using h j⟩
    have := h j
    split at this
    · exact this.le
    · exact this

/-- The tie-break winner beats every other alternative strictly or ties it with a smaller
index. -/
theorem tieBreakWinner_iff_lt_or_eq [LinearOrder ι] {s : ι → β} {i : ι} :
    TieBreakWinner s i ↔ ∀ j, j ≠ i → s j < s i ∨ s j = s i ∧ i < j := by
  constructor
  · intro h j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Or.inl (h.2 j lt)
    · rcases (h.1 j).lt_or_eq with l | e
      · exact Or.inl l
      · exact Or.inr ⟨e, gt⟩
  · intro h
    refine ⟨fun j => ?_, fun j lt => ?_⟩
    · by_cases e : j = i
      · rw [e]
      · rcases h j e with l | ⟨e', _⟩
        · exact l.le
        · exact e'.le
    · rcases h j (ne_of_lt lt) with l | ⟨_, gt⟩
      · exact l
      · exact absurd lt (not_lt_of_gt gt)

/-- Every nonempty finite family has a tie-break winner. -/
theorem TieBreakWinner.exists [LinearOrder ι] [Fintype ι] [Nonempty ι] (s : ι → β) :
    ∃ i, TieBreakWinner s i := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  let M := Finset.univ.filter fun i => s i = s m
  have ne : M.Nonempty := ⟨m, by simp [M]⟩
  refine ⟨M.min' ne, fun j => ?_, fun j lt => ?_⟩
  · have mem := Finset.min'_mem M ne
    simp only [M, Finset.mem_filter] at mem
    rw [mem.2]
    exact hm j (Finset.mem_univ j)
  · have mem := Finset.min'_mem M ne
    simp only [M, Finset.mem_filter] at mem
    rw [mem.2]
    refine lt_of_le_of_ne (hm j (Finset.mem_univ j)) fun e => ?_
    exact absurd (Finset.min'_le M j (by simp [M, e])) (not_le_of_gt lt)

end Linear

section Margin

/-- `i` beats every other alternative by more than the margin `b`. -/
def MarginWinner (s : ι → ℝ) (b : ℝ) (i : ι) : Prop := ∀ j, j ≠ i → s j + b < s i

theorem MarginWinner.strictWinner {s : ι → ℝ} {b : ℝ} {i : ι} (h : MarginWinner s b i)
    (hb : 0 ≤ b) : StrictWinner s i :=
  fun j ne => by linarith [h j ne]

theorem marginWinner_zero {s : ι → ℝ} {i : ι} : MarginWinner s 0 i ↔ StrictWinner s i := by
  simp [MarginWinner, StrictWinner]

theorem MarginWinner.mono {s : ι → ℝ} {b c : ℝ} {i : ι} (h : MarginWinner s b i) (le : c ≤ b) :
    MarginWinner s c i :=
  fun j ne => by linarith [h j ne]

/-- A margin survives a coordinatewise perturbation of size at most `ε` with a loss of `2ε`. -/
theorem MarginWinner.perturb {s t : ι → ℝ} {b ε : ℝ} {i : ι} (h : MarginWinner s b i)
    (close : ∀ j, |t j - s j| ≤ ε) : MarginWinner t (b - 2 * ε) i := by
  intro j ne
  have hj := abs_le.mp (close j)
  have hi := abs_le.mp (close i)
  linarith [h j ne]

end Margin

end RankingsWithoutFrequencies.Foundations.Choice
