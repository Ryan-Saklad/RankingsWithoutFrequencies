module

public import RankingsWithoutFrequencies.Foundations.Combinatorics.IntegralMaxFlowStatement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-! # Integral maximum flow on a finite directed multigraph

Ford and Fulkerson, *Maximal Flow Through a Network* (1956),
https://doi.org/10.4153/CJM-1956-045-5, and their labeling algorithm (1957),
https://doi.org/10.4153/CJM-1957-024-0. See also Elias, Feinstein and
Shannon (1956), https://doi.org/10.1109/TIT.1956.1056816.

Lean precedents include Jaden Wong, *Formalized Network Flows*,
https://hexagonmath.org/pdf/2612.07560v1, and CLRS-Lean, Theorem 24.6,
https://tanktechnology.github.io/CLRS-Lean/CLRSLean/FourthEdition/Chapter_24/Section_24_6_MaxFlow_MinCut/.

Here edges have individual identities, allowing loops, parallel and opposite
edges. Choose an integer optimum and a largest set of vertices admitting
unit increases from the source supported inside the set. Unused residual
capacity across the cut would enlarge that set. This proof records the
unit movements themselves, avoiding a separate path or loop-erasure API.
-/

namespace RankingsWithoutFrequencies.Foundations.Combinatorics

open Finset

namespace IntegralFlow

variable {E X : Type*} [Fintype E] [DecidableEq X]

/-- Net flow leaving a vertex, with each edge counted separately. -/
noncomputable def net (src dst : E → X) (g : E → ℝ) (v : X) : ℝ :=
  (∑ e with src e = v, g e) - (∑ e with dst e = v, g e)

private theorem net_nat (src dst : E → X) (f : E → ℕ) (v : X) :
    net src dst (fun e => (f e:ℝ)) v =
      (↑(∑ e with src e = v, f e) : ℝ) - ↑(∑ e with dst e = v, f e) := by
  simp [net]

private theorem net_update [DecidableEq E] (src dst : E → X)
    (g : E → ℕ) (a : E) (z : ℕ) (x : X) :
    net src dst (fun e => (Function.update g a z e : ℝ)) x =
      net src dst (fun e => (g e:ℝ)) x +
        ((if src a = x then (z:ℝ)-g a else 0) -
         (if dst a = x then (z:ℝ)-g a else 0)) := by
  have one (S : Finset E) : (∑ e ∈ S, (Function.update g a z e : ℝ)) =
      (∑ e ∈ S, (g e : ℝ)) + (if a ∈ S then (z:ℝ)-g a else 0) := by
    calc
      _ = ∑ e ∈ S, ((g e:ℝ) + if a = e then (z:ℝ)-g a else 0) := by
        refine sum_congr rfl ?_
        intro e _
        by_cases h : a = e
        · subst e
          simp
        · have he : e ≠ a := fun h' => h h'.symm
          rw [Function.update_of_ne he, ite_eq_right h, add_zero]
      _ = _ := by rw [sum_add_distrib, sum_ite_eq]
  unfold net
  rw [one, one]
  simp only [mem_filter, mem_univ, true_and]
  ring

/-- Each vertex in the set admits a unit movement from the source, changing
only internal edges. The source itself uses the unchanged assignment. -/
private def Certified (src dst : E → X) (cap f : E → ℕ) (s : X) (S : Finset X) : Prop :=
  s ∈ S ∧ ∀ v ∈ S, ∃ g : E → ℕ,
    (∀ e, g e ≤ cap e) ∧ (∀ e, g e ≠ f e → src e ∈ S ∧ dst e ∈ S) ∧
    ∀ x, net src dst (fun e => (g e:ℝ)) x =
      net src dst (fun e => (f e:ℝ)) x + (if s = x then 1 else 0) - (if v = x then 1 else 0)

private theorem Certified.extend {src dst : E → X} {cap f : E → ℕ} {s : X} {S : Finset X}
    (h : Certified src dst cap f s S) {u v : X} (inside : u ∈ S) (outside : v ∉ S)
    (a : E) (step : (src a = u ∧ dst a = v ∧ f a < cap a) ∨
      (dst a = u ∧ src a = v ∧ 0 < f a)) :
    Certified src dst cap f s (insert v S) := by
  classical
  refine ⟨mem_insert_of_mem h.1, ?_⟩
  intro w hw
  rcases mem_insert.mp hw with eq | old
  · subst w
    obtain ⟨g,capacity,support,movement⟩ := h.2 u inside
    have untouched : g a = f a := by
      by_contra ne
      obtain ⟨fromMem,toMem⟩ := support a ne
      rcases step with ⟨_,toEq,_⟩ | ⟨_,fromEq,_⟩
      · exact outside (toEq ▸ toMem)
      · exact outside (fromEq ▸ fromMem)
    obtain ⟨z,hz,effect⟩ : ∃ z : ℕ, z ≤ cap a ∧ ∀ x : X,
        ((if src a = x then (z:ℝ)-g a else 0) - (if dst a = x then (z:ℝ)-g a else 0)) =
          (if u = x then 1 else 0) - (if v = x then 1 else 0) := by
      rcases step with ⟨hs,hd,hfree⟩ | ⟨hd,hs,hpos⟩
      · refine ⟨g a+1, by omega, ?_⟩
        intro x
        simp [hs,hd]
      · refine ⟨g a-1, Nat.sub_le _ _ |>.trans (capacity a), ?_⟩
        intro x
        have drop : ((g a-1 : ℕ):ℝ) - g a = -1 := by
          rw [Nat.cast_sub (show 1 ≤ g a by omega), Nat.cast_one]
          ring
        rw [drop,hs,hd]
        split_ifs <;> ring
    refine ⟨Function.update g a z, ?_, ?_, ?_⟩
    · intro e
      by_cases eq : e = a
      · subst e
        simpa only [Function.update_self] using hz
      · simpa only [Function.update_of_ne eq] using capacity e
    · intro e he
      by_cases eq : e = a
      · subst e
        rcases step with ⟨hs,hd,_⟩ | ⟨hd,hs,_⟩ <;> simp [hs,hd,inside]
      · rw [Function.update_of_ne eq] at he
        exact ⟨mem_insert_of_mem (support e he).1, mem_insert_of_mem (support e he).2⟩
    · intro x
      rw [net_update src dst g a z x, effect x, movement x]
      ring
  · obtain ⟨g,capacity,support,movement⟩ := h.2 w old
    exact ⟨g,capacity,fun e he =>
      ⟨mem_insert_of_mem (support e he).1, mem_insert_of_mem (support e he).2⟩,movement⟩

/-- A certificate for a greatest possible value among integer flows. -/
private theorem integer_optimum (src dst : E → X) (cap : E → ℕ) (s t : X) :
    ∃ f : E → ℕ, (∀ e, f e ≤ cap e) ∧
      (∀ x, x ≠ s → x ≠ t → net src dst (fun e => (f e:ℝ)) x = 0) ∧
      ∀ g : E → ℕ, (∀ e, g e ≤ cap e) →
        (∀ x, x ≠ s → x ≠ t → net src dst (fun e => (g e:ℝ)) x = 0) →
        net src dst (fun e => (g e:ℝ)) s ≤ net src dst (fun e => (f e:ℝ)) s := by
  classical
  let B := ∀ e, Fin (cap e + 1)
  let R (q : B) (e : E) : ℝ := (q e).val
  let F := univ.filter fun q : B => ∀ x, x ≠ s → x ≠ t → net src dst (R q) x = 0
  have nonempty : F.Nonempty := by
    refine ⟨fun e => ⟨0,Nat.succ_pos _⟩, ?_⟩
    simp [F,net,R]
  obtain ⟨q,hq,opt⟩ := F.exists_max_image (fun q => net src dst (R q) s) nonempty
  refine ⟨fun e => (q e).val, fun e => Nat.le_of_lt_succ (q e).isLt,
    (mem_filter.mp hq).2, ?_⟩
  intro g hg hbal
  exact opt (fun e => ⟨g e, Nat.lt_succ_of_le (hg e)⟩) (mem_filter.mpr ⟨mem_univ _,hbal⟩)

/-- Summing over the cut cancels all internal edges. -/
private theorem sum_net (src dst : E → X) (g : E → ℝ) (S : Finset X) :
    ∑ x ∈ S, net src dst g x =
      ∑ e, ((if src e ∈ S then g e else 0) - (if dst e ∈ S then g e else 0)) := by
  have each (endpt : E → X) : (∑ x ∈ S, ∑ e with endpt e = x, g e) =
      ∑ e, if endpt e ∈ S then g e else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq]
  simp only [net,sum_sub_distrib,each]

/-- Across a cut tight in both directions, every feasible competitor has
at most the same net value. -/
private theorem net_le_of_cut (src dst : E → X) {cap f : E → ℕ} {s t : X} {S : Finset X}
    (hs : s ∈ S) (ht : t ∉ S)
    (hbal : ∀ x, x ≠ s → x ≠ t → net src dst (fun e => (f e:ℝ)) x = 0)
    (out : ∀ e, src e ∈ S → dst e ∉ S → f e = cap e)
    (into : ∀ e, dst e ∈ S → src e ∉ S → f e = 0)
    (g : E → ℝ) (h0 : ∀ e, 0 ≤ g e) (hc : ∀ e, g e ≤ cap e)
    (hd : ∀ x, x ≠ s → x ≠ t → net src dst g x = 0) :
    net src dst g s ≤ net src dst (fun e => (f e:ℝ)) s := by
  have cancel (w : E → ℝ) (hw : ∀ x, x ≠ s → x ≠ t → net src dst w x = 0) :
      (∑ x ∈ S, net src dst w x) = net src dst w s :=
    sum_eq_single_of_mem _ hs fun x hx hxs => hw x hxs (fun hxt => ht (hxt ▸ hx))
  rw [← cancel g hd, ← cancel _ hbal, sum_net, sum_net]
  refine sum_le_sum ?_
  intro e _
  by_cases a : src e ∈ S
  · by_cases b : dst e ∈ S
    · simp [a,b]
    · simpa only [ite_eq_left a,ite_eq_right b,sub_zero,out e a b] using hc e
  · by_cases b : dst e ∈ S
    · simp [a,b,into e b a,h0 e]
    · simp [a,b]

end IntegralFlow

open IntegralFlow

/-- Ford–Fulkerson integrality with real competitors and arbitrary edges
entering or leaving either terminal. -/
theorem exists_integral_max_flow_net : IntegralMaxFlowNet := by
  classical
  intro E X _ _ _ src dst cap s t hne
  obtain ⟨f,hf,hbal,opt⟩ := integer_optimum src dst cap s t
  let sets := (univ : Finset X).powerset.filter (Certified src dst cap f s)
  have valid (A : Finset X) : A ∈ sets ↔ Certified src dst cap f s A := by simp [sets]
  have nonempty : sets.Nonempty := by
    refine ⟨{s},(valid _).mpr ⟨mem_singleton_self _,?_⟩⟩
    intro v hv
    rw [mem_singleton.mp hv]
    exact ⟨f,hf,fun _ h => (h rfl).elim,fun x => by ring⟩
  obtain ⟨S,hS,maximal⟩ := sets.exists_max_image card nonempty
  have closed {v : X} (outside : v ∉ S) (larger : Certified src dst cap f s (insert v S)) :
      False := by
    have bigger := maximal _ ((valid _).mpr larger)
    rw [card_insert_of_notMem outside] at bigger
    omega
  have cert := (valid _).mp hS
  have ht : t ∉ S := by
    intro mem
    obtain ⟨g,capg,_,movement⟩ := cert.2 t mem
    have bigger := opt g capg (by
      intro x hs ht
      rw [movement x, hbal x hs ht, ite_eq_right hs.symm, ite_eq_right ht.symm]
      ring)
    rw [movement s, ite_eq_left rfl, ite_eq_right hne.symm] at bigger
    linarith
  have out (e : E) (a : src e ∈ S) (b : dst e ∉ S) : f e = cap e := by
    refine (hf e).eq_of_not_lt ?_
    intro h
    exact closed b (cert.extend a b e (.inl ⟨rfl,rfl,h⟩))
  have into (e : E) (a : dst e ∈ S) (b : src e ∉ S) : f e = 0 := by
    by_contra ne
    exact closed b (cert.extend a b e (.inr ⟨rfl,rfl,Nat.pos_of_ne_zero ne⟩))
  refine ⟨f,hf,?_,?_⟩
  · intro x hs ht'
    have eq := hbal x hs ht'
    rw [net_nat,sub_eq_zero] at eq
    exact_mod_cast eq
  · intro g hg hc hd
    have upper := net_le_of_cut src dst cert.1 ht hbal out into g hg hc
      (fun x hx hxt => sub_eq_zero.mpr (hd x hx hxt))
    rw [net_nat] at upper
    exact upper

/-- Integral optimum measured just by the outgoing flow, for networks
where every edge entering the source has zero capacity. -/
theorem exists_integral_max_flow : IntegralMaxFlow := by
  intro E X _ _ _ src dst cap s t hne no_in
  obtain ⟨f,hf,bal,opt⟩ := exists_integral_max_flow_net src dst cap s t hne
  refine ⟨f,hf,bal,?_⟩
  intro g hg hc hd
  have empty : (∑ e with dst e = s, g e) = 0 := by
    refine sum_eq_zero ?_
    intro e he
    have bound := hc e
    rw [no_in e (mem_filter.mp he).2,Nat.cast_zero] at bound
    exact le_antisymm bound (hg e)
  have upper := opt g hg hc hd
  rw [empty,sub_zero] at upper
  exact upper.trans (sub_le_self _ (Nat.cast_nonneg _))

end RankingsWithoutFrequencies.Foundations.Combinatorics
