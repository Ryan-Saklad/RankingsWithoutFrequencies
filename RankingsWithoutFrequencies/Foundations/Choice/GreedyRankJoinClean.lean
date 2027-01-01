module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinIsolation
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinShort

/-! # Checking the optional words with the same occurrence oracle -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {L : Finset I} {t k n : ℕ}
    {W : Set (Finset X)} {H F : Finset (↥L → Bool)}

/-- An isolating set of profile coordinates checks the word by a single
query in the original test system. -/
theorem Testable.query {x : ↥L → Bool} (test : Testable H x t) (w : X → I → Bool) :
    ∃ S : Finset I, S.card ≤ t ∧ ∀ A B, profiles w L A ⊆ H → profiles w L B ⊆ H →
      reply w A S = reply w B S → (x ∈ profiles w L A ↔ x ∈ profiles w L B) := by
  obtain ⟨R, fit, unique⟩ := test
  let S := R.image Subtype.val
  have transfer (A B) (sub : profiles w L B ⊆ H) (same : reply w A S = reply w B S)
      (hit : x ∈ profiles w L A) : x ∈ profiles w L B := by
    obtain ⟨v, hv, vx⟩ := mem_image.mp hit
    obtain ⟨u, hu, eq⟩ := match_word same hv
    have mem : code w L u ∈ profiles w L B := mem_image_of_mem _ hu
    exact mem_image.mpr ⟨u, hu, unique _ (sub mem) fun i hi =>
      (eq i.1 (mem_image_of_mem _ hi)).trans (congrFun vx i)⟩
  exact ⟨S, card_image_le.trans fit, fun A B ha hb eq =>
    ⟨transfer A B hb eq, transfer B A ha eq.symm⟩⟩

/-- Resolve all but the permitted tolerance, with one query per
candidate and without any promise that different individuals have
different profiles on the current list. -/
theorem prune (cap : k ≤ 2*t) (pop : ∀ A ∈ W, A.card ≤ k)
    (few : n ≤ t) (bound : F.card ≤ n)
    (known : ∀ A ∈ W, H ⊆ profiles w L A ∧ profiles w L A ⊆ H ∪ F) :
    Solves w W (fun A => Covers (profiles w L A) (tolerance t k)) t n := by
  induction n generalizing W H F with
  | zero =>
    exact Solves.constant (H, F) fun A ha =>
      ⟨(known A ha).1, (known A ha).2, bound.trans (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases done : F.card ≤ tolerance t k
    · exact Solves.constant (H, F) fun A ha => ⟨(known A ha).1, (known A ha).2, done⟩
    by_cases full : k ≤ H.card
    · refine Solves.constant (H, ∅) ?_
      intro A ha
      have mem := (known A ha).1
      have eq := eq_of_subset_of_card_le mem (card_image_le.trans ((pop A ha).trans full))
      exact ⟨mem, by simpa using eq.ge, by simp⟩
    obtain ⟨x, hx, can⟩ := find_testable (lt_of_not_ge full) cap
      (bound.trans few) (lt_of_not_ge done)
    obtain ⟨S, size, read⟩ := can.query w
    apply Solves.round {S} (by simpa) (k := n) (by simp [Nat.add_comm])
    intro A ha
    let K := if x ∈ profiles w L A then insert x H else H
    have lower : H ⊆ K := by unfold K; split <;> simp
    refine ih (H := K) (F := F.erase x) (fun B h => pop B h.1) (by omega)
      (by rw [card_erase_of_mem hx]; omega) ?_
    rintro B ⟨hb, ans⟩
    have eq := read A B (known A ha).2 (known B hb).2 (ans S (mem_singleton_self _))
    refine ⟨?_, ?_⟩
    · unfold K
      split
      · exact insert_subset (eq.mp (by assumption)) (known B hb).1
      · exact (known B hb).1
    intro y hy
    by_cases h : y = x
    · subst y
      exact mem_union_left _ (by simp [K, eq.mpr hy])
    rcases mem_union.mp ((known B hb).2 hy) with old | opt
    · exact mem_union_left _ (lower old)
    · exact mem_union_right _ (mem_erase.mpr ⟨h, opt⟩)

/-- Compose two adaptive strategies, restricting the second to populations
compatible with the output of the first. -/
theorem follow {O R : Type*} {G : Finset X → O → Prop} {J : Finset X → R → Prop}
    {U : Set (Finset X)} {d : ℕ} (first : Solves w W G t n) (sub : U ⊆ W)
    (enough : n + k ≤ d)
    (next : ∀ o, Solves w {A | A ∈ U ∧ G A o} J t k) : Solves w U J t d := by
  obtain ⟨T, size, good⟩ := first
  unfold Solves at next
  choose F fit ok using next
  refine ⟨T.bind F, ?_, ?_⟩
  · intro r
    have here := fit (T.run r) r
    constructor
    · rw [Sequence.QueryTree.depth_bind]
      exact (Nat.add_le_add (size r).1 here.1).trans enough
    · intro S hs
      rw [Sequence.QueryTree.queries_bind] at hs
      exact (List.mem_append.mp hs).elim ((size r).2 S) (here.2 S)
  · intro A ha
    rw [Sequence.QueryTree.run_bind]
    exact ok _ A ⟨ha, good A (sub ha)⟩

/-- Clean up the bounded short list. The tolerance vanishes with a
population cap of at most t+1. -/
theorem short_clean (w : X → I → Bool) (ht : 512 ≤ t) (cap : k ≤ 2*t)
    (len : L.card ≤ 3*t) :
    Solves w {A | A.card ≤ k}
      (fun A => Covers (profiles w L A) (tolerance t k)) t 14000 := by
  have sub : {A : Finset X | A.card ≤ k} ⊆ {A | A.card ≤ 2*t} :=
    fun _ h => Nat.le_trans h cap
  refine follow (weakJoinShort w t L ht len) sub (k := 28) (by decide) ?_
  intro p
  by_cases small : p.2.card ≤ 28
  · exact prune cap (fun _ h => h.1) (by omega) small (fun _ h => ⟨h.2.1, h.2.2.1⟩)
  · exact Solves.constant p (fun _ h => (small h.2.2.2).elim)

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
