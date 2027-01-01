module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersOrdinaryStatement

@[expose] public section

/-! # Using an ordinary sorting network to sort by hidden rank -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

variable {V : Type*} [LinearOrder V] {n D : ℕ}

/-- For ordinary comparisons the Boolean gate is the indicated minimum
or maximum, including when the two inputs coincide. -/
theorem SortLayer.apply_min_max (L : SortLayer n) (x : Fin n → V) (i : Fin n) :
    SortLayer.apply L (fun z => decide (z.1 ≤ z.2)) x i =
      if (L i).2.2 then min (x (L i).1) (x (L i).2.1)
      else max (x (L i).1) (x (L i).2.1) := by
  unfold SortLayer.apply
  by_cases h : x (L i).1 ≤ x (L i).2.1
  · cases (L i).2.2 <;> simp [h]
  · have h' := (lt_of_not_ge h).le
    cases (L i).2.2 <;> simp [h, min_eq_right h', max_eq_left h']

/-- Applying the hidden ranking after one layer gives exactly the
ordinary layer applied to the vector of ranks. -/
theorem SortLayer.apply_rank (L : SortLayer n) (r : Equiv.Perm V) (x : Fin n → V) :
    r ∘ SortLayer.apply L (rankComparisonBit r) x =
      SortLayer.apply L (fun z => decide (z.1 ≤ z.2)) (r ∘ x) := by
  funext i
  exact apply_ite r (rankComparisonBit r (x (L i).1, x (L i).2.1) = (L i).2.2)
    (x (L i).1) (x (L i).2.1)

/-- The same layers operate on names with rank comparisons or on ranks
with ordinary comparisons. -/
theorem runLayers_rank (r : Equiv.Perm V) (L : List (SortLayer n)) (x : Fin n → V) :
    r ∘ runLayers (rankComparisonBit r) L x =
      runLayers (fun z => decide (z.1 ≤ z.2)) L (r ∘ x) := by
  induction L generalizing x with
  | nil => rfl
  | cons l L ih => rw [runLayers_cons, runLayers_cons, ih, SortLayer.apply_rank]

/-- Sorting the ranks recovers a monotone rearrangement of the input
names because the hidden ranking is injective. -/
theorem OrdinaryLogDepthSort.logDepthSort (h : OrdinaryLogDepthSort V D) : LogDepthSort V D := by
  intro n hn
  obtain ⟨L, hd, hs⟩ := h n hn
  refine ⟨L, hd, ?_⟩
  intro r x
  obtain ⟨hm, hr⟩ := hs (r ∘ x)
  rw [← runLayers_rank] at hm hr
  refine ⟨hm, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hr (Set.mem_range_self i)
  exact ⟨j, r.injective hj⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
