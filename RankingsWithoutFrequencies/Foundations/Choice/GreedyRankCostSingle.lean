module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeCount
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Counting by varying one member of a population -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

/-- With any fixed k−1 members and one variable member, a query has at
most 2^t replies. This applies to arbitrary objects and binary tests. -/
theorem WeakBatch.single_count {X I : Type*} [Fintype X] {w : X → I → Bool}
    {k t q : ℕ} (hk : 1 ≤ k) (room : k ≤ Fintype.card X)
    (plan : Solves w {A | A.card = k} (fun A E => E = A) t q) :
    Fintype.card X - k + 1 ≤ 2^(q*t) := by
  obtain ⟨D,_,sz⟩ := exists_subset_card_eq
    (show k-1 ≤ (univ : Finset X).card by rw [card_univ]; omega)
  let U := univ \ D
  let pick (a : ↥U) (_ : Unit) := a.val
  let pop (a : ↥U) := D ∪ univ.image (pick a)
  have eq (a : ↥U) : pop a = insert a.val D := by
    ext x
    simp [pop,pick]
  have away (a : ↥U) : a.val ∉ D := (mem_sdiff.mp a.property).2
  have size (a : ↥U) : (pop a).card = k := by
    rw [eq,card_insert_of_notMem (away a)]
    omega
  have inj : Function.Injective pop := by
    intro a b same
    rw [eq,eq] at same
    have mem : a.val ∈ insert b.val D := same ▸ mem_insert_self _ _
    exact Subtype.ext ((mem_insert.mp mem).resolve_right (away a))
  have bit (i : I) : ∃ f : ↥U → Bool, ∀ a b, f a = f b →
      ∀ j, w (pick a j) i = w (pick b j) i :=
    ⟨fun a => w a.val i, fun _ _ h _ => h⟩
  obtain ⟨T,cost,success⟩ := plan
  have bound := WeakBatch.count_success pop inj (WeakBatch.column_code pick D bit)
    t q T (fun _ => cost _)
  have ok (A) (ha : A ∈ univ.image pop) : T.run (reply w A) = A := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    exact success _ (size a)
  rw [filter_true_of_mem ok,card_image_of_injective _ inj,card_univ,Fintype.card_coe] at bound
  unfold U at bound
  rw [card_sdiff_of_subset (subset_univ _),card_univ,sz] at bound
  omega

set_option exponentiation.threshold 1024 in
private theorem small_factorials {n : ℕ} (low : 5 ≤ n) (high : n < 32) :
    n*n < Nat.factorial n ∧ 2^(n*n) ≤ (Nat.factorial n - n*n + 1)^13 := by
  interval_cases n <;> decide

/-- On five through thirty-one names, even a single variable ranking
gives qt ≥ n²/13 uniformly for all k up to n². -/
theorem RankSlope.small_count {V : Type*} [Fintype V] [LinearOrder V] {t q k : ℕ}
    (low : 5 ≤ Fintype.card V) (high : Fintype.card V < 32)
    (hk : 1 ≤ k) (cap : k ≤ Fintype.card V * Fintype.card V)
    (plan : Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A E => E = A) t q) :
    Fintype.card V * Fintype.card V ≤ 13*(q*t) := by
  obtain ⟨room, bound⟩ := small_factorials low high
  have count := WeakBatch.single_count hk (by rw [Fintype.card_perm]; exact cap.trans room.le) plan
  rw [Fintype.card_perm] at count
  have power := bound.trans (Nat.pow_le_pow_left (show Nat.factorial (Fintype.card V) -
    Fintype.card V * Fintype.card V + 1 ≤ 2^(q*t) by omega) 13)
  rw [← pow_mul, mul_comm (q*t)] at power
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp power

end RankingsWithoutFrequencies.Foundations.Choice
