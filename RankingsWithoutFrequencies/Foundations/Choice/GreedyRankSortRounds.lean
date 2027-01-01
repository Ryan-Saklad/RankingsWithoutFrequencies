module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortBlock
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortRoundsBudget

@[expose] public section

/-! # Parallel evaluation of comparison networks

The grouping argument of Alon, Azar and Vishkin (FOCS 1986, §2.3)
uses the output of each block of layers to choose the next batch of
comparisons. The number of rounds depends only on the depth and the
width, even when the answers in different rounds are inconsistent.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset RankingsWithoutFrequencies.Foundations.Sequence

variable {n y : ℕ} {V : Type*}

/-- Execute up to `h` consecutive layers per round. A round asks for
every comparison that might be used within its block. -/
noncomputable def layerRoundTree (h : ℕ) : ℕ → List (SortLayer n) → (Fin n → V) →
    QueryTree (Finset (V × V)) (V × V → Bool) (Fin n → V)
  | 0, _, x => .done x
  | d + 1, L, x =>
    .ask (sortBlockQueries (L.take h) x) fun a =>
      layerRoundTree h d (L.drop h) (runLayers a (L.take h) x)

/-- The depth of the schedule is independent of the oracle answers. -/
theorem layerRoundTree_depth (h d : ℕ) (L : List (SortLayer n)) (x : Fin n → V)
    (o : Finset (V × V) → V × V → Bool) : (layerRoundTree h d L x).depth o = d := by
  unfold QueryTree.depth
  induction d generalizing L x with
  | zero => rfl
  | succ d ih =>
    rw [layerRoundTree, QueryTree.queries_ask, List.length_cons, ih]

/-- A schedule whose span fits the width uses at most `n * y` ordered
pairs in each round along every path. -/
theorem layerRoundTree_queries {h : ℕ} (hy : 1 ≤ y) (hb : h ≤ 1 ∨ 4 ^ h ≤ y)
    (d : ℕ) (L : List (SortLayer n)) (x : Fin n → V)
    (o : Finset (V × V) → V × V → Bool) :
    ∀ S ∈ (layerRoundTree h d L x).queries o, S.card ≤ n * y := by
  induction d generalizing L x with
  | zero => simp [layerRoundTree]
  | succ d ih =>
    intro S hs
    rw [layerRoundTree, QueryTree.queries_ask, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact sortBlockQueries_card_le _ _ (by rw [List.length_take]; exact min_le_left _ _) hy hb
    · exact ih _ _ S hs

/-- Every pair queried along any path consists of two input names. -/
theorem layerRoundTree_queries_subset (h d : ℕ) (L : List (SortLayer n))
    (x : Fin n → V) {U : Finset V} (hx : ∀ i, x i ∈ U)
    (o : Finset (V × V) → V × V → Bool) :
    ∀ S ∈ (layerRoundTree h d L x).queries o, S ⊆ U ×ˢ U := by
  induction d generalizing L x with
  | zero => simp [layerRoundTree]
  | succ d ih =>
    intro S hs
    rw [layerRoundTree, QueryTree.queries_ask, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact sortBlockQueries_subset _ x hx
    · refine ih _ _ ?_ S hs
      exact fun i => sortBlockAncestors_subset _ _ hx i (runLayers_mem_ancestors _ _ _ i)

/-- Once the schedule covers all the layers, masking the unrequested
comparisons in each round preserves the final tuple. -/
theorem layerRoundTree_run (f : V × V → Bool) (h d : ℕ)
    (L : List (SortLayer n)) (x : Fin n → V) (hl : L.length ≤ h * d) :
    (layerRoundTree h d L x).run (parallelBits f) = runLayers f L x := by
  induction d generalizing L x with
  | zero =>
    have e : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [e, layerRoundTree]
  | succ d ih =>
    have ht : (L.drop h).length ≤ h * d := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega
    rw [layerRoundTree, QueryTree.run_ask, runLayers_parallelBits, ih _ _ ht]
    simpa only [List.take_append_drop] using (runLayers_append f (L.take h) (L.drop h) x).symm

theorem sortLayerRounds (V : Type*) : SortLayerRounds V := by
  intro n y hy L x
  let h := sortRoundSpan y
  let d := L.length ⌈/⌉ h
  refine ⟨layerRoundTree h d L x, fun o => ⟨layerRoundTree_depth _ _ _ _ o,
    layerRoundTree_queries hy (sortRoundSpan_budget hy) d L x o⟩, ?_⟩
  exact fun f => layerRoundTree_run f h d L x
    ((ceilDiv_le_iff_le_mul (sortRoundSpan_pos y)).mp (le_refl d))

/-- The logarithmic bound with an explicit constant and no order
assumption on the values flowing through the comparison network. -/
theorem parallelEval_of_logDepth_explicit (V : Type*) : LogDepthLayerRounds V := by
  intro D n y hn hy L hl x
  obtain ⟨T, hs, he⟩ := sortLayerRounds V hy L x
  refine ⟨T, fun f => ⟨?_, (hs (parallelBits f)).2, he f⟩⟩
  rw [(hs (parallelBits f)).1]
  exact sortRoundBudget_le hn hy hl

/-- One positive constant suffices for all network sizes and all positive
width multipliers at the given logarithmic depth coefficient. -/
theorem parallelEval_of_logDepth (V : Type*) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n y : ℕ), 2 ≤ n → 1 ≤ y →
      ∀ L : List (SortLayer n), L.length ≤ D * Nat.clog 2 n →
      ∀ x : Fin n → V,
        ∃ T : QueryTree (Finset (V × V)) (V × V → Bool) (Fin n → V),
          ∀ f : V × V → Bool,
            let o := parallelBits f
            (T.depth o : ℝ) ≤ C * (1 + Real.logb 2 n / Real.logb 2 (1 + (y : ℝ))) ∧
            (∀ S ∈ T.queries o, S.card ≤ n * y) ∧ T.run o = runLayers f L x :=
  ⟨1 + 8 * (D : ℝ), by positivity, parallelEval_of_logDepth_explicit V D⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
