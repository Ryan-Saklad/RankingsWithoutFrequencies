module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortScheduleExec

@[expose] public section

/-! # From comparator-network sorting to ordinary logarithmic-depth layers

The compiler realizes the critical-path bound with no loss in depth. A
comparison swaps its two inputs or leaves them both in place. Thus the
same layers preserve all inputs with multiplicities, even when several
wires initially hold the same value. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

namespace SortSchedule

variable {n D : ℕ} {V : Type*} [LinearOrder V]

/-- Mapping structured comparators to their pair of wire indices gives
the same depth as folding the corresponding updates on the source list. -/
theorem depth_map {α : Type*} (f : α → Fin n × Fin n) (cs : List α) :
    depth (cs.map f) = (cs.foldl (fun s a => depthStep s (f a)) (fun _ => 0, 0)).2 := by
  rw [depth, List.foldl_map]

/-- Executing the mapped list agrees with applying the source comparisons
using their projected wire indices. -/
theorem exec_map {α : Type*} (f : α → Fin n × Fin n) (cs : List α) (x : Fin n → V) :
    exec (cs.map f) x = cs.foldl (fun y a => execStep y (f a)) x := by
  rw [exec, List.foldl_map]

/-- A comparator acts as the identity or a transposition of the wires. -/
theorem execStep_permutation (x : Fin n → V) (c : Fin n × Fin n) :
    ∃ σ : Equiv.Perm (Fin n), execStep x c = x ∘ σ := by
  by_cases h : x c.1 ≤ x c.2
  · refine ⟨Equiv.refl _, ?_⟩
    funext i
    simp only [execStep, min_eq_left h, max_eq_right h, Function.comp_apply, Equiv.refl_apply]
    split_ifs <;> subst_vars <;> rfl
  · refine ⟨Equiv.swap c.1 c.2, ?_⟩
    have hne : c.1 ≠ c.2 := fun e => h (by rw [e])
    funext i
    rw [execStep, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
      Function.comp_apply]
    by_cases ha : i = c.1
    · rw [ha, ite_eq_left rfl, Equiv.swap_apply_left]
    by_cases hb : i = c.2
    · rw [hb, ite_eq_right hne.symm, ite_eq_left rfl, Equiv.swap_apply_right]
    rw [ite_eq_right ha, ite_eq_right hb, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Every execution rearranges the input positions, with a permutation
which may depend on the values being compared. -/
theorem exec_permutation (cs : List (Fin n × Fin n)) (x : Fin n → V) :
    ∃ σ : Equiv.Perm (Fin n), exec cs x = x ∘ σ := by
  induction cs generalizing x with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons c cs ih =>
    obtain ⟨σ, hs⟩ := ih (execStep x c)
    obtain ⟨τ, ht⟩ := execStep_permutation x c
    exact ⟨σ.trans τ, hs.trans (congrArg (fun f => f ∘ σ) ht)⟩

/-- Sequential execution preserves the set of input values. -/
theorem range_exec (cs : List (Fin n × Fin n)) (x : Fin n → V) :
    Set.range (exec cs x) = Set.range x := by
  obtain ⟨σ, hσ⟩ := exec_permutation cs x
  rw [hσ, σ.surjective.range_comp]

/-- The same logarithmic-depth constant works for ordinary sorting layers
as for comparator lists measured by their critical paths. -/
theorem ordinaryLogDepthSort_of_networks (h : LogDepthNetworks V D) :
    OrdinaryLogDepthSort V D := by
  intro n hn
  obtain ⟨cs, hd, hs⟩ := h n hn
  refine ⟨layers cs, (length_layers cs).trans_le hd, fun x => ?_⟩
  rw [runLayers_layers, range_exec]
  exact ⟨hs x, Set.Subset.rfl⟩

/-- The same layer lists also sort by any hidden permutation of the labels. -/
theorem logDepthSort_of_networks (h : LogDepthNetworks V D) :
    LogDepthSort V D :=
  (ordinaryLogDepthSort_of_networks h).logDepthSort

end SortSchedule
end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
