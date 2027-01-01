module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortScheduleWires
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersOrdinary

@[expose] public section

/-! # Correctness of critical-path scheduling

A pair of wires is idle throughout the suffix starting at its assigned
layer. Installing a comparator there is equivalent to executing it at the
end of any prefix that contains the assigned layer. This argument avoids
any requirement that the original comparator list appear in layer order. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

namespace SortSchedule

variable {n : ℕ} {V : Type*} [LinearOrder V]
  {i : Fin n} {l : SortLayer n} {c : Fin n × Fin n}

theorem Idle.apply (h : Idle l i) (x : Fin n → V) :
    SortLayer.apply l (fun z => decide (z.1 ≤ z.2)) x i = x i := by
  rw [SortLayer.apply_min_max, h.1]
  simp

/-- At a free pair of positions, installing a comparator in the layer
has the same effect as executing the comparator just after that layer. -/
theorem apply_install (ha : Idle l c.1) (hb : Idle l c.2) (x : Fin n → V) :
    SortLayer.apply (install l c) (fun z => decide (z.1 ≤ z.2)) x =
      execStep (SortLayer.apply l (fun z => decide (z.1 ≤ z.2)) x) c := by
  funext i
  rw [execStep, ha.apply, hb.apply, SortLayer.apply_min_max, SortLayer.apply_min_max]
  by_cases h1 : i = c.1
  · simp [install, h1]
  by_cases h2 : i = c.2
  · simp only [install, ite_eq_right h1, ite_eq_left h2, Bool.false_eq_true, ite_false]
  simp only [install, ite_eq_right h1, ite_eq_right h2]

/-- Moving a comparator across a layer that leaves both of its wires idle
does not affect the vector produced by the two operations. -/
theorem apply_execStep (ha : Idle l c.1) (hb : Idle l c.2) (x : Fin n → V) :
    SortLayer.apply l (fun z => decide (z.1 ≤ z.2)) (execStep x c) =
      execStep (SortLayer.apply l (fun z => decide (z.1 ≤ z.2)) x) c := by
  funext i
  by_cases h1 : i = c.1
  · subst i
    rw [ha.apply, execStep, execStep, ha.apply, hb.apply]
  by_cases h2 : i = c.2
  · subst i
    rw [hb.apply, execStep, execStep, ha.apply, hb.apply]
  obtain ⟨h11, h12⟩ := ha.2 i h1
  obtain ⟨h21, h22⟩ := hb.2 i h2
  simp only [SortLayer.apply, execStep, ite_eq_right h1, ite_eq_right h2, ite_eq_right h11,
    ite_eq_right h12, ite_eq_right h21, ite_eq_right h22]

/-- State of all wires after the first `d` scheduled layers. -/
def afterLayers (A : ℕ → SortLayer n) (d : ℕ) (x : Fin n → V) : Fin n → V :=
  runLayers (fun z => decide (z.1 ≤ z.2)) ((List.range d).map A) x

theorem afterLayers_succ (A : ℕ → SortLayer n) (d : ℕ) (x : Fin n → V) :
    afterLayers A (d + 1) x =
      SortLayer.apply (A d) (fun z => decide (z.1 ≤ z.2)) (afterLayers A d x) := by
  simp only [afterLayers, List.range_succ, List.map_append, List.map_singleton, runLayers_append,
    runLayers_cons, runLayers_nil]

/-- Before its assigned layer the new comparator has no effect. After that
layer it is equivalent to applying this comparator to the prefix output. -/
theorem afterLayers_insert {A : ℕ → SortLayer n} {k : ℕ}
    (hf : ∀ d, k ≤ d → Idle (A d) c.1 ∧ Idle (A d) c.2)
    (d : ℕ) (x : Fin n → V) :
    afterLayers (insertGate A k c) d x =
      if k < d then execStep (afterLayers A d x) c else afterLayers A d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [afterLayers_succ, afterLayers_succ, ih, insertGate]
    rcases lt_trichotomy d k with h | rfl | h
    · rw [ite_eq_right h.ne, ite_eq_right (not_lt.mpr h.le),
        ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt h))]
    · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      exact apply_install (hf _ le_rfl).1 (hf _ le_rfl).2 _
    · rw [ite_eq_right h.ne', ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
      exact apply_execStep (hf _ h.le).1 (hf _ h.le).2 _

/-- Any prefix through the maximum completion time computes the full
sequential output, with extra layers acting as identities. -/
theorem afterLayers_schedule (cs : List (Fin n × Fin n)) (d : ℕ) (x : Fin n → V)
    (hd : (schedule cs).1.2 ≤ d) : afterLayers (schedule cs).2 d x = exec cs x := by
  induction cs using List.reverseRecOn with
  | nil =>
    change afterLayers (emptyPlan n) d x = x
    clear hd
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [afterLayers_succ, ih]
      funext i
      exact Idle.apply (l := emptyPlan n d) (i := i) ⟨rfl, fun _ hj => ⟨hj, hj⟩⟩ x
  | append_singleton cs c ih =>
    rw [schedule_append] at hd ⊢
    have htime : max (schedule cs).1.2 (slot (schedule cs).1 c + 1) ≤ d := hd
    have hfree (t : ℕ) (ht : slot (schedule cs).1 c ≤ t) :
        Idle ((schedule cs).2 t) c.1 ∧ Idle ((schedule cs).2 t) c.2 :=
      ⟨idle_from_clock cs t c.1 ((le_max_left _ _).trans ht),
        idle_from_clock cs t c.2 ((le_max_right _ _).trans ht)⟩
    change afterLayers (insertGate _ _ _) d x = _
    rw [afterLayers_insert hfree, ite_eq_left (show slot (schedule cs).1 c < d by omega),
      ih (by omega)]
    simp only [exec, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The critical-depth layer list and the input comparator list have
identical outputs on every vector, with arbitrary repeated values. -/
theorem runLayers_layers (cs : List (Fin n × Fin n)) (x : Fin n → V) :
    runLayers (fun z => decide (z.1 ≤ z.2)) (layers cs) x = exec cs x :=
  afterLayers_schedule cs (depth cs) x (schedule_depth cs).le

end SortSchedule

open SortSchedule

/-- The critical-path recurrence computes an attainable depth, with a
fixed layer list of disjoint comparators independent of input values. -/
theorem comparatorDepthSchedule : ComparatorDepthSchedule :=
  fun _ cs => ⟨length_layers cs, fun _ hl => isPairLayer_of_mem hl,
    fun _ _ x => runLayers_layers cs x⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
