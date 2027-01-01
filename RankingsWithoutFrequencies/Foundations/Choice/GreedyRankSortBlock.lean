module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortBlockStatement

@[expose] public section

/-! # Simulating layers of two-input gates with one comparison query

In the first layer each gate can receive just one pair of labels. At
each subsequent layer the two ancestor sets can each double, so the
number of candidate input pairs grows by at most a factor of four.
Summing the resulting geometric progression counts every comparison
that can affect the block, independently of how the wires share inputs.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset
open scoped Classical

variable {n : ℕ} {V : Type*}

theorem sortBlockAncestors_append_singleton (L : List (SortLayer n)) (l : SortLayer n)
    (x : Fin n → V) (i : Fin n) :
    sortBlockAncestors (L ++ [l]) x i =
      sortBlockAncestors L x (l i).1 ∪ sortBlockAncestors L x (l i).2.1 := by
  simp only [sortBlockAncestors, sortBlockState, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sortBlockQueries_append_singleton (L : List (SortLayer n)) (l : SortLayer n)
    (x : Fin n → V) :
    sortBlockQueries (L ++ [l]) x = sortBlockQueries L x ∪ l.inputPairs (sortBlockAncestors L x) := by
  simp only [sortBlockQueries, sortBlockAncestors, sortBlockState, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Each two-input layer can at most double the number of ancestors of a wire. -/
theorem sortBlockAncestors_card (L : List (SortLayer n)) (x : Fin n → V) (i : Fin n) :
    (sortBlockAncestors L x i).card ≤ 2 ^ L.length := by
  induction L using List.reverseRecOn generalizing i with
  | nil => simp [sortBlockAncestors, sortBlockState]
  | append_singleton L l ih =>
    rw [sortBlockAncestors_append_singleton, List.length_append, List.length_singleton,
      pow_succ, Nat.mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add (ih _) (ih _))

/-- Every ancestor is an original input label, also for repeated inputs. -/
theorem sortBlockAncestors_subset (L : List (SortLayer n)) (x : Fin n → V)
    {U : Finset V} (hx : ∀ i, x i ∈ U) (i : Fin n) : sortBlockAncestors L x i ⊆ U := by
  induction L using List.reverseRecOn generalizing i with
  | nil => exact singleton_subset_iff.mpr (hx i)
  | append_singleton L l ih =>
    rw [sortBlockAncestors_append_singleton]
    exact union_subset (ih _) (ih _)

/-- The block only compares labels from the supplied input domain. -/
theorem sortBlockQueries_subset (L : List (SortLayer n)) (x : Fin n → V)
    {U : Finset V} (hx : ∀ i, x i ∈ U) : sortBlockQueries L x ⊆ U ×ˢ U := by
  induction L using List.reverseRecOn with
  | nil => exact empty_subset _
  | append_singleton L l ih =>
    rw [sortBlockQueries_append_singleton]
    refine union_subset ih ?_
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact product_subset_product (sortBlockAncestors_subset L x hx (l i).1)
      (sortBlockAncestors_subset L x hx (l i).2.1) hi

/-- The label on a wire belongs to its ancestor set for any oracle. -/
theorem runLayers_mem_ancestors (f : V × V → Bool) (L : List (SortLayer n))
    (x : Fin n → V) (i : Fin n) :
    runLayers f L x i ∈ sortBlockAncestors L x i := by
  induction L using List.reverseRecOn generalizing i with
  | nil => exact mem_singleton_self _
  | append_singleton L l ih =>
    rw [sortBlockAncestors_append_singleton, runLayers_append, runLayers_cons, runLayers_nil]
    unfold SortLayer.apply
    split
    · exact mem_union_left _ (ih _)
    · exact mem_union_right _ (ih _)

/-- Agreement on every pair of ancestors of one output suffices to
determine that output, irrespective of all other oracle answers. -/
theorem runLayers_eq_of_ancestor_pairs {f g : V × V → Bool}
    (L : List (SortLayer n)) (x : Fin n → V) (i : Fin n)
    (h : Set.EqOn f g ↑(sortBlockAncestors L x i ×ˢ sortBlockAncestors L x i)) :
    runLayers f L x i = runLayers g L x i := by
  induction L using List.reverseRecOn generalizing i with
  | nil => rfl
  | append_singleton L l ih =>
    let a := sortBlockAncestors L x (l i).1
    let b := sortBlockAncestors L x (l i).2.1
    rw [sortBlockAncestors_append_singleton] at h
    have hl := ih (l i).1 (fun _ hp => h
      (product_subset_product (show a ⊆ a ∪ b from subset_union_left) subset_union_left hp))
    have hr := ih (l i).2.1 (fun _ hp => h
      (product_subset_product (show b ⊆ a ∪ b from subset_union_right) subset_union_right hp))
    have hbit : f (runLayers g L x (l i).1, runLayers g L x (l i).2.1) =
        g (runLayers g L x (l i).1, runLayers g L x (l i).2.1) :=
      h (mem_product.mpr ⟨mem_union_left b (runLayers_mem_ancestors g L x _),
        mem_union_right a (runLayers_mem_ancestors g L x _)⟩)
    rw [runLayers_append, runLayers_append, runLayers_cons, runLayers_cons,
      runLayers_nil, runLayers_nil]
    unfold SortLayer.apply
    rw [hl, hr, hbit]

/-- At a given depth, a gate can receive only an ordered pair from
the product of its two ancestor sets. -/
theorem SortLayer.inputPairs_card (l : SortLayer n) (L : List (SortLayer n)) (x : Fin n → V) :
    (l.inputPairs (sortBlockAncestors L x)).card ≤ n * 4 ^ L.length := by
  have h (i : Fin n) (_ : i ∈ univ) :
      (sortBlockAncestors L x (l i).1 ×ˢ sortBlockAncestors L x (l i).2.1).card ≤ 4 ^ L.length := by
    rw [card_product]
    refine (Nat.mul_le_mul (sortBlockAncestors_card L x _) (sortBlockAncestors_card L x _)).trans ?_
    rw [← mul_pow]
    exact le_rfl
  simpa only [SortLayer.inputPairs, card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ _ (4 ^ L.length) h

/-- The block cost is at most the sum of `n * 4^j` over the layers
indexed by depth `j` starting at zero. -/
theorem sortBlockQueries_card_geometric (L : List (SortLayer n)) (x : Fin n → V) :
    3 * (sortBlockQueries L x).card + n ≤ n * 4 ^ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [sortBlockQueries, sortBlockState]
  | append_singleton L l ih =>
    rw [sortBlockQueries_append_singleton, List.length_append, List.length_singleton,
      pow_succ, ← Nat.mul_assoc]
    have h := card_union_le (sortBlockQueries L x) (l.inputPairs (sortBlockAncestors L x))
    have hc := l.inputPairs_card L x
    omega

theorem sortBlockQueries_card (L : List (SortLayer n)) (x : Fin n → V) :
    (sortBlockQueries L x).card ≤ n * 4 ^ L.length := by
  have := sortBlockQueries_card_geometric L x
  omega

theorem sortBlockQueries_card_one (L : List (SortLayer n)) (x : Fin n → V)
    (h : L.length ≤ 1) : (sortBlockQueries L x).card ≤ n := by
  have h' := (sortBlockQueries_card_geometric L x).trans
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 4) h))
  rw [pow_one] at h'
  omega

/-- An admissible upper bound on block length pays for the whole
nonadaptive query, including a shorter last block. -/
theorem sortBlockQueries_card_le (L : List (SortLayer n)) (x : Fin n → V)
    {h y : ℕ} (hlen : L.length ≤ h) (hy : 1 ≤ y) (hb : h ≤ 1 ∨ 4 ^ h ≤ y) :
    (sortBlockQueries L x).card ≤ n * y := by
  rcases hb with h1 | h4
  · exact (sortBlockQueries_card_one L x (hlen.trans h1)).trans
      (by simpa using Nat.mul_le_mul_left n hy)
  · exact (sortBlockQueries_card L x).trans
      (Nat.mul_le_mul_left n ((Nat.pow_le_pow_right (by decide : 0 < 4) hlen).trans h4))

/-- Two oracles agreeing on the block query induce identical tuples
at the end of the block. -/
theorem runLayers_eq_of_sortBlockQueries {f g : V × V → Bool}
    (L : List (SortLayer n)) (x : Fin n → V)
    (h : Set.EqOn f g (sortBlockQueries L x : Set (V × V))) :
    runLayers f L x = runLayers g L x := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L l ih =>
    rw [sortBlockQueries_append_singleton] at h
    have he := ih (fun _ hp => h (mem_union_left _ hp))
    rw [runLayers_append, runLayers_append, he, runLayers_cons, runLayers_cons,
      runLayers_nil, runLayers_nil]
    funext i
    have hbit : f (runLayers g L x (l i).1, runLayers g L x (l i).2.1) =
        g (runLayers g L x (l i).1, runLayers g L x (l i).2.1) :=
      h (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i,
        mem_product.mpr ⟨runLayers_mem_ancestors g L x _, runLayers_mem_ancestors g L x _⟩⟩))
    unfold SortLayer.apply
    rw [hbit]

/-- Filling every unqueried comparison with a dummy answer leaves the
entire block output unchanged. -/
theorem runLayers_parallelBits (f : V × V → Bool) (L : List (SortLayer n)) (x : Fin n → V) :
    runLayers (parallelBits f (sortBlockQueries L x)) L x = runLayers f L x := by
  apply runLayers_eq_of_sortBlockQueries
  intro p hp
  exact ite_eq_left hp

theorem sortBlockSimulation (V : Type*) : SortBlockSimulation V := by
  intro n L x
  exact ⟨fun i => ⟨sortBlockAncestors_card L x i, fun _ _ => runLayers_eq_of_ancestor_pairs L x i⟩,
    sortBlockQueries_card_geometric L x, sortBlockQueries_card_one L x,
    fun f => runLayers_parallelBits f L x⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
