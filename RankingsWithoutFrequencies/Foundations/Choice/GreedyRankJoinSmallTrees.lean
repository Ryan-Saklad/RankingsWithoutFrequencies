module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallBit
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinAdaptive

/-! # Simulating decision trees at every admissible width -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

open RankingsWithoutFrequencies.Foundations.Sequence

variable {w : X → I → Bool} {L : Finset I} {t k d : ℕ}
    {W : Set (Finset X)} {p : Lists L}

/-- Extend by a fixed set of tests, one at a time. After every addition
there are at most k old candidates for the next one. -/
theorem read_bits (width : Admissible t k) (size : Sizes W k t)
    (haveList : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p) (Y : Finset I) :
    Solves w W (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k)) t ((k+1)*Y.card) := by
  induction Y using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact Solves.constant p haveList
  | @insert i Y fresh ih =>
    rw [union_insert, card_insert_of_notMem fresh, Nat.mul_succ]
    refine follow ih (fun _ h => h) (k := k+1) le_rfl ?_
    intro q
    by_cases few : (close k q).card ≤ k
    · obtain ⟨T, legal, ok⟩ := weakJoinAppendBit w t k (L ∪ Y) (close k q) i width few
      exact ⟨T, legal, fun A ha => ok A ⟨(size A ha.1).1,
        (ha.2.close_bound (size A ha.1).1).1⟩⟩
    · exact Solves.constant (∅, ∅) fun A ha => (few
        (ha.2.close_bound (size A ha.1).1).2).elim

/-- One empty query distinguishes the empty population. All nonempty
populations give the same single word on the empty set. -/
theorem initial_bits (w : X → I → Bool) (width : Admissible t k) (size : Sizes W k t)
    (L : Finset I) :
    Solves w W (fun A => Covers (profiles w L A) (tolerance t k)) t
      (1 + (k+1)*L.card) := by
  apply Solves.round {∅} (by simp) (k := (k+1)*L.card) (by simp)
  intro A ha
  let U := {B | B ∈ W ∧ Agree w {∅} A B}
  let emptyWord := profiles w ∅ A
  have transfer (B C) (eq : reply w B ∅ = reply w C ∅) :
      profiles w ∅ B ⊆ profiles w ∅ C := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz, same⟩ := match_word eq hx
    exact mem_image.mpr ⟨z, hz, funext fun i => same _ i.2⟩
  have cover (B) (hb : B ∈ U) :
      Covers (profiles w ∅ B) (tolerance t k) (emptyWord, ∅) := by
    have eq := hb.2 _ (mem_singleton_self _)
    exact ⟨transfer A B eq, fun _ h => mem_union_left _ (transfer B A eq.symm h), by simp⟩
  have plan := read_bits width (W := U) (fun B hb => size B hb.1) cover L
  rw [empty_union] at plan
  exact plan

/-- With an already known profile list, advance all current profiles
by one decision at a time. At most k new tests enter at each level. -/
theorem simulate_bits (width : Admissible t k) (size : Sizes W k t)
    (haveList : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    {T : (↥L → Bool) → QueryTree I Bool X} (idn : Identifies w W L T d) :
    Solves w W (fun A out => out = A) t ((k+1)*(k*d)) := by
  induction d generalizing W L with
  | zero => simpa using at_end idn size haveList
  | succ d ih =>
    by_cases ne : W.Nonempty
    case neg => exact Solves.constant ∅ fun A ha => (ne ⟨A, ha⟩).elim
    obtain ⟨A, ha⟩ := ne
    have few := ((haveList A ha).close_bound (size A ha).1).2
    have keep (x) (hx : x ∈ possible W) : code w L x ∈ close k p := by
      obtain ⟨B, hb, mem⟩ := hx
      exact ((haveList B hb).close_bound (size B hb).1).1 (mem_image_of_mem _ mem)
    obtain ⟨Y, batch, R, next⟩ := advance_all idn (close k p) few keep
    have plans := read_bits width size haveList Y
    refine follow plans (fun _ h => h) (k := (k+1)*(k*d)) ?_ ?_
    · rw [← mul_add, Nat.mul_succ k d, add_comm (k*d)]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right batch _)
    intro q
    refine ih (p := q) (T := R) (fun B hb => size B hb.1) (fun _ h => h.2) ?_
    rintro x ⟨B, hb, mem⟩
    exact next x ⟨B, hb.1, mem⟩

end WeakJoin

open WeakJoin

/-- Exact recovery after a shared list and individual binary trees.
The bound holds even at widths one, two and three. -/
theorem weakJoinSequential {X I : Type*} : WeakJoinSequential X I := by
  intro w t k d L T width trees
  let W := {A : Finset X | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
  have size : Sizes W k t := fun _ h => h
  have start := initial_bits w width size L
  refine follow start (fun _ h => h) (k := (k+1)*(k*d)) (by rw [add_assoc, mul_add]) ?_
  intro p
  exact simulate_bits width (p := p) (T := T) (d := d)
    (fun _ h => h.1) (fun _ h => h.2) (fun x _ => trees x)

end RankingsWithoutFrequencies.Foundations.Choice
