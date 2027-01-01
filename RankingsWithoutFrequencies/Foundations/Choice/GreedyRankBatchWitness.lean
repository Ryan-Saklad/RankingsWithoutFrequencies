module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement

/-! # First violations are visible from joint occurrence reports -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

variable {m t : ℕ} {w : X → I → Bool} {g : I → Bool}
  {A B : Finset X} {S E Y : Finset I} {D : Fin m → Finset I}

/-- Equality of oracle replies at width t is exactly agreement of weak reports. -/
theorem reply_iff : (∀ S : Finset I, S.card ≤ t → reply w A S = reply w B S) ↔
    SameWeakPatterns w t A B := by
  constructor
  · intro h T le f
    change f ∈ reply w A T ↔ f ∈ reply w B T
    rw [h T le]
  · exact fun h T le => Set.ext fun f => h T le f

/-- Any realized word has a witness in the other population. -/
theorem match_word (h : reply w A S = reply w B S) {x : X} (hx : x ∈ A) :
    ∃ z ∈ B, ∀ i ∈ S, w z i = w x i := by
  have mem : w x ∈ reply w A S := ⟨x, hx, fun _ _ => rfl⟩
  rw [h] at mem
  exact mem

/-- Use a fixed ordering of each block, shared by all respondents. -/
noncomputable def firstMiss (g v : I → Bool) (S : Finset I) : Finset I :=
  (S.toList.find? (fun i => decide (v i ≠ g i))).toFinset

theorem firstMiss_card (g v : I → Bool) (S : Finset I) : (firstMiss g v S).card ≤ 1 := by
  unfold firstMiss
  cases S.toList.find? (fun i => decide (v i ≠ g i)) <;> simp

theorem firstMiss_subset (g v : I → Bool) (S : Finset I) : firstMiss g v S ⊆ S := by
  intro j hj
  exact Finset.mem_toList.mp (List.mem_of_find?_eq_some (a := j)
    (p := fun i => decide (v i ≠ g i)) (Option.mem_toFinset.mp hj))

theorem firstMiss_congr {u v : I → Bool} (h : ∀ i ∈ S, u i = v i) :
    firstMiss g u S = firstMiss g v S := by
  unfold firstMiss
  refine congrArg Option.toFinset (List.find?_congr rfl fun i hi => ?_)
  rw [h i (Finset.mem_toList.mp hi)]

theorem passes_firstMiss {x : X} (ok : passes w g (firstMiss g (w x) S) x) :
    passes w g S x := by
  cases h : S.toList.find? (fun i => decide (w x i ≠ g i)) with
  | none =>
    intro i hi
    by_contra bad
    exact (List.find?_eq_none.mp h i (Finset.mem_toList.mpr hi)) (decide_eq_true bad)
  | some j =>
    have bad : w x j ≠ g j := of_decide_eq_true
      (List.find?_some (p := fun i => decide (w x i ≠ g i)) (a := j) h)
    exact (bad (ok j (Option.mem_toFinset.mpr h))).elim

/-- Collect first-failed tests separately for each word in the batch. -/
noncomputable def marks (w : X → I → Bool) (g : I → Bool)
    (D : Fin m → Finset I) (Y : Finset I) (A : Finset X) (y : ↥Y → Bool) : Finset I :=
  (A.filter fun x => code w Y x = y).biUnion fun x =>
    univ.biUnion fun j => firstMiss g (w x) (D j)

/-- One word per member, at most one marked coordinate per member and block. -/
theorem marks_cost :
    ∑ y, (marks w g D Y A y).card ≤ m * A.card := by
  let cls (y : ↥Y → Bool) := A.filter fun x => code w Y x = y
  have each (y : ↥Y → Bool) : (marks w g D Y A y).card ≤ ∑ _ ∈ cls y, m := by
    refine card_biUnion_le.trans (sum_le_sum fun x _ => card_biUnion_le.trans ?_)
    simpa using (sum_le_sum (s := univ) fun j _ => firstMiss_card g (w x) (D j))
  refine (sum_le_sum fun y _ => each y).trans ?_
  rw [show ∑ y, ∑ _ ∈ cls y, m = ∑ _ ∈ A, m from
    sum_fiberwise_of_maps_to (g := code w Y) (fun _ _ => mem_univ _) (fun _ => m)]
  simp [Nat.mul_comm]

theorem marks_subset (sub : ∀ j, D j ⊆ E) (y : ↥Y → Bool) : marks w g D Y A y ⊆ E := by
  intro i hi
  obtain ⟨x, _, h⟩ := mem_biUnion.mp hi
  obtain ⟨j, _, h'⟩ := mem_biUnion.mp h
  exact sub j (firstMiss_subset g (w x) _ h')

/-- The marked sets depend only on the answers to the m first-round queries. -/
theorem marks_eq (h : ∀ j, reply w A (Y ∪ D j) = reply w B (Y ∪ D j)) :
    marks w g D Y A = marks w g D Y B := by
  suffices sub : ∀ P Q, (∀ j, reply w P (Y ∪ D j) = reply w Q (Y ∪ D j)) →
      ∀ y, marks w g D Y P y ⊆ marks w g D Y Q y from
    funext fun y => Subset.antisymm (sub A B h y) (sub B A (fun j => (h j).symm) y)
  intro P Q eq y i hi
  obtain ⟨x, hx, hit⟩ := mem_biUnion.mp hi
  obtain ⟨xp, word⟩ := mem_filter.mp hx
  obtain ⟨j, hj, miss⟩ := mem_biUnion.mp hit
  obtain ⟨z, zq, same⟩ := match_word (eq j) xp
  have zy : code w Y z = y :=
    (show code w Y z = code w Y x from funext fun k =>
      same k.1 (mem_union_left _ k.2)).trans word
  refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨zq, zy⟩, mem_biUnion.mpr ⟨j, hj, ?_⟩⟩
  rw [firstMiss_congr (v := w x) (fun k hk => same k (mem_union_right _ hk))]
  exact miss

/-- A word-specific certificate recognizes the entire cell among the members
with that word, regardless of the size of the population. -/
theorem passes_marks (sub : ∀ j, D j ⊆ E) (cover : ∀ i ∈ E, ∃ j, i ∈ D j)
    {x : X} (hx : x ∈ A) :
    passes w g E x ↔ passes w g (marks w g D Y A (code w Y x)) x := by
  refine ⟨fun ok i hi => ok i (marks_subset sub _ hi), ?_⟩
  intro ok i hi
  obtain ⟨j, hj⟩ := cover i hi
  apply passes_firstMiss (S := D j) _ i hj
  exact fun k hk => ok k (mem_biUnion.mpr
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩, mem_biUnion.mpr ⟨j, mem_univ _, hk⟩⟩)

end WeakBatch

end RankingsWithoutFrequencies.Foundations.Choice
