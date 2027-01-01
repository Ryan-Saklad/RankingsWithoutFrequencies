module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankLinearRetention
import Mathlib.Tactic

@[expose] public section

/-! # Tight cuts as interfaces for ranking flows

The capacity of a separating cut exceeds the flow value by exactly its
unused outgoing capacity plus the incoming return flow. At equality all
feasible flows of that value agree on every crossing edge, so their two
sides can be combined independently. An edge with an attainable positive
load strictly below its capacity lies entirely on one side of every such
cut. In particular a terminal edge admitting one unit at capacity two
cannot cross a tight cut of a three-unit packing.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace LinearFlowCut

variable {E X : Type*} [Fintype E] [DecidableEq X]

/-- Integral flow conservation, including the net source and sink terms. -/
def Conserved (src dst : E → X) (s t : X) (f : E → ℕ) (k : ℕ) : Prop :=
  ∀ v, (∑ e with dst e = v, f e) + (if v = s then k else 0) =
    (∑ e with src e = v, f e) + (if v = t then k else 0)

variable {src dst : E → X} {s t : X} {f g d : E → ℕ} {k : ℕ} {S : Finset X}

/-- Cut capacity equals the transported volume plus return flow and
unused outgoing capacity. -/
theorem Conserved.cut_slack (hf : Conserved src dst s t f k) (fit : f ≤ d)
    (hs : s ∈ S) (ht : t ∉ S) :
    (∑ e with src e ∈ S ∧ dst e ∉ S, d e) =
      k + (∑ e with src e ∉ S ∧ dst e ∈ S, f e) +
        ∑ e with src e ∈ S ∧ dst e ∉ S, (d e - f e) := by
  have byEndpoint (p : E → X) :
      (∑ v ∈ S, ∑ e with p e = v, f e) = ∑ e, if p e ∈ S then f e else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq]
  have bal := sum_congr (s₁ := S) rfl (fun v _ => hf v)
  rw [sum_add_distrib, sum_add_distrib, byEndpoint dst, byEndpoint src,
    sum_ite_eq', sum_ite_eq', ite_eq_left hs, ite_eq_right ht] at bal
  have cross :
      (∑ e, if src e ∈ S then f e else 0) + (∑ e with src e ∉ S ∧ dst e ∈ S, f e) =
      (∑ e, if dst e ∈ S then f e else 0) + (∑ e with src e ∈ S ∧ dst e ∉ S, f e) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro e _
    by_cases a : src e ∈ S <;> by_cases b : dst e ∈ S <;> simp [a, b]
  have split : (∑ e with src e ∈ S ∧ dst e ∉ S, f e) +
      (∑ e with src e ∈ S ∧ dst e ∉ S, (d e - f e)) =
      ∑ e with src e ∈ S ∧ dst e ∉ S, d e := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun e _ => Nat.add_sub_of_le (fit e))
  omega

/-- A cut of capacity at most the feasible volume is saturated on every
forward edge, with zero flow on all reverse edges. -/
theorem Conserved.anchor_saturated (hf : Conserved src dst s t f k) (fit : f ≤ d)
    (hs : s ∈ S) (ht : t ∉ S) (tight : (∑ e with src e ∈ S ∧ dst e ∉ S, d e) ≤ k) :
    (∀ e, src e ∈ S → dst e ∉ S → f e = d e) ∧
      ∀ e, src e ∉ S → dst e ∈ S → f e = 0 := by
  rw [hf.cut_slack fit hs ht] at tight
  constructor
  · intro e out inn
    have bound := single_le_sum (f := fun j => d j - f j) (fun _ _ => Nat.zero_le _)
      (show e ∈ univ.filter (fun j => src j ∈ S ∧ dst j ∉ S) from
        mem_filter.mpr ⟨mem_univ _, out, inn⟩)
    exact le_antisymm (fit e) (by omega)
  · intro e out inn
    have bound := single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (show e ∈ univ.filter (fun j => src j ∉ S ∧ dst j ∈ S) from
        mem_filter.mpr ⟨mem_univ _, out, inn⟩)
    omega

/-- An edge admitting a strictly intermediate load at volume `k` has
both endpoints on the same side of a tight cut at that volume. -/
theorem Conserved.anchor_excludes (hf : Conserved src dst s t f k) (fit : f ≤ d)
    (hs : s ∈ S) (ht : t ∉ S) (tight : (∑ e with src e ∈ S ∧ dst e ∉ S, d e) ≤ k)
    {e : E} (pos : 0 < f e) (slack : f e < d e) :
    src e ∈ S ↔ dst e ∈ S := by
  obtain ⟨full, none⟩ := hf.anchor_saturated fit hs ht tight
  exact ⟨fun h => Classical.byContradiction fun h' => slack.ne (full e h h'),
    fun h => Classical.byContradiction fun h' => pos.ne' (none e h' h)⟩

/-- The upstream side of one feasible flow and the downstream side of any
other of the same volume can be joined along a tight separating cut. -/
theorem Conserved.anchor_splice (hf : Conserved src dst s t f k)
    (hg : Conserved src dst s t g k) (fit : f ≤ d) (gfit : g ≤ d)
    (hs : s ∈ S) (ht : t ∉ S) (tight : (∑ e with src e ∈ S ∧ dst e ∉ S, d e) ≤ k) :
    let w := fun e => if src e ∈ S then f e else g e
    Conserved src dst s t w k ∧ w ≤ d ∧
      ∀ e, w e = if dst e ∈ S then f e else g e := by
  intro w
  obtain ⟨ff, fr⟩ := hf.anchor_saturated fit hs ht tight
  obtain ⟨gf, gr⟩ := hg.anchor_saturated gfit hs ht tight
  have join (e : E) : w e = if dst e ∈ S then f e else g e := by
    unfold w
    split_ifs with a b b
    · rfl
    · exact (ff e a b).trans (gf e a b).symm
    · exact (gr e a b).trans (fr e a b).symm
    · rfl
  refine ⟨?_, fun e => by unfold w; split; exact fit e; exact gfit e, join⟩
  intro v
  have incoming : (∑ e with dst e = v, w e) =
      ∑ e with dst e = v, (if v ∈ S then f e else g e) := by
    refine sum_congr rfl ?_
    intro e he
    rw [join, (mem_filter.mp he).2]
  have outgoing : (∑ e with src e = v, w e) =
      ∑ e with src e = v, (if v ∈ S then f e else g e) := by
    refine sum_congr rfl ?_
    intro e he
    unfold w
    rw [(mem_filter.mp he).2]
  rw [incoming, outgoing]
  by_cases side : v ∈ S
  · simpa only [side, ite_true] using hf v
  · simpa only [side, ite_false] using hg v

end LinearFlowCut

open RankPrefix LinearFlowCut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {f g d : V → Finset V → ℕ} {k : ℕ} {S : Finset (Finset V)}

/-- The directed network conservation law is equivalent to ranking
conservation on weights vanishing on invalid edges. -/
theorem integralRankFlow_iff_conserved (zero : ∀ i A, i ∉ A → f i A = 0) :
    IntegralRankFlow f k ↔
      Conserved gapBottomLin Prod.snd ∅ univ (fun e => f e.1 e.2) k := by
  constructor
  · intro hf A
    rw [sum_from_gap_lin f zero, sum_into_gap_lin]
    exact hf.balance A
  · intro hf
    refine ⟨zero, ?_⟩
    intro A
    rw [← sum_from_gap_lin f zero, ← sum_into_gap_lin]
    exact hf A

/-- Every crossing load in a ranking flow is fixed by a tight cut. -/
theorem IntegralRankFlow.anchor_saturated (hf : IntegralRankFlow f k)
    (fit : f ≤ d) (hs : ∅ ∈ S) (ht : univ ∉ S)
    (tight : (∑ e : V × Finset V with e.2.erase e.1 ∈ S ∧ e.2 ∉ S, d e.1 e.2) ≤ k) :
    (∀ i A, A.erase i ∈ S → A ∉ S → f i A = d i A) ∧
      ∀ i A, A.erase i ∉ S → A ∈ S → f i A = 0 := by
  obtain ⟨sat, rev⟩ := ((integralRankFlow_iff_conserved hf.zero_of_notMem).mp hf).anchor_saturated
    (d := fun e : V × Finset V => d e.1 e.2) (fun e : V × Finset V => fit e.1 e.2) hs ht tight
  exact ⟨fun i A => sat (i,A), fun i A => rev (i,A)⟩

/-- No terminal edge of capacity two admitting a load of one in a
three-unit ranking flow can cross a cut of capacity three. Each edge
may use a different witnessing flow. -/
theorem RankPrefix.anchor_excludes (hs : ∅ ∈ S) (ht : univ ∉ S)
    (tight : (∑ e : V × Finset V with e.2.erase e.1 ∈ S ∧ e.2 ∉ S, d e.1 e.2) ≤ 3)
    {i : V} {A : Finset V} (two : d i A = 2)
    (one : ∃ h, IntegralRankFlow h 3 ∧ h ≤ d ∧ h i A = 1) :
    A.erase i ∈ S ↔ A ∈ S := by
  obtain ⟨h, flow, fit, eq⟩ := one
  have cf := (integralRankFlow_iff_conserved flow.zero_of_notMem).mp flow
  exact cf.anchor_excludes (d := fun e : V × Finset V => d e.1 e.2) (fun e : V × Finset V => fit e.1 e.2)
    hs ht tight (e := (i,A)) (by change 0 < h i A; omega)
      (by change h i A < d i A; omega)

/-- Ranking flows can exchange their downstream portions at a tight cut. -/
theorem IntegralRankFlow.anchor_splice (hf : IntegralRankFlow f k) (hg : IntegralRankFlow g k)
    (fit : f ≤ d) (gfit : g ≤ d) (hs : ∅ ∈ S) (ht : univ ∉ S)
    (tight : (∑ e : V × Finset V with e.2.erase e.1 ∈ S ∧ e.2 ∉ S, d e.1 e.2) ≤ k) :
    let w := fun i (A : Finset V) => if A.erase i ∈ S then f i A else g i A
    IntegralRankFlow w k ∧ w ≤ d ∧ ∀ i A, w i A = if A ∈ S then f i A else g i A := by
  intro w
  have cf := (integralRankFlow_iff_conserved hf.zero_of_notMem).mp hf
  have cg := (integralRankFlow_iff_conserved hg.zero_of_notMem).mp hg
  obtain ⟨cw, fits, same⟩ := cf.anchor_splice cg (d := fun e : V × Finset V => d e.1 e.2)
    (fun e : V × Finset V => fit e.1 e.2) (fun e : V × Finset V => gfit e.1 e.2) hs ht tight
  have zero : ∀ i A, i ∉ A → w i A = 0 := by
    intro i A hi
    simp [w, hf.zero_of_notMem i A hi, hg.zero_of_notMem i A hi]
  exact ⟨(integralRankFlow_iff_conserved zero).mpr cw, fun i A => fits (i,A),
    fun i A => same (i,A)⟩

end RankingsWithoutFrequencies.Foundations.Choice
