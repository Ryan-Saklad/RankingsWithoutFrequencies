module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankOptimizedStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankThreshold
public import RankingsWithoutFrequencies.Foundations.Combinatorics.IntegralMaxFlow
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankDyadicCut
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankDyadicDeficit
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankEgyptianRetention
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeightedRetention
import Mathlib.Tactic

@[expose] public section

/-! # Linear retention for greedy rank decompositions

For a scale `h > 0`, assign each permitted edge of load `c` the integer
capacity `⌊c / h⌋`. Multiplying the optimum by `h` gives a rounded flow
profile `F h` bounded between `(1 - h) U` and `U`, for unrestricted value `U`.

A second flow gives capacity one also to edges in `[h/b, h)`. Greedily
exhausting paths up to a chosen bottleneck leaves room for a convex
combination of the high paths and additional rounded flows. Induction
on the remaining load thus bounds the price of partial extraction.
Comparing these cuts across scales proves retention for every event
tested edge by edge. Taking all the low paths without the additional
flows gives simpler bounds using the same argument.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Combinatorics
open scoped Classical

universe u

/-! ### Max-flow / min-cut duality on top of `IntegralMaxFlow` -/

namespace LinearFlowCut

variable {E X : Type*} [Fintype E] [DecidableEq X]

private theorem net_nat (src dst : E → X) (f : E → ℕ) (v : X) :
    IntegralFlow.net src dst (fun e => (f e : ℝ)) v =
      (↑(∑ e with src e = v, f e) : ℝ) - ↑(∑ e with dst e = v, f e) := by
  simp [IntegralFlow.net]

private theorem net_update [DecidableEq E] (src dst : E → X)
    (g : E → ℕ) (a : E) (z : ℕ) (x : X) :
    IntegralFlow.net src dst (fun e => (Function.update g a z e : ℝ)) x =
      IntegralFlow.net src dst (fun e => (g e : ℝ)) x +
        ((if src a = x then (z : ℝ) - g a else 0) -
         (if dst a = x then (z : ℝ) - g a else 0)) := by
  have one (S : Finset E) : (∑ e ∈ S, (Function.update g a z e : ℝ)) =
      (∑ e ∈ S, (g e : ℝ)) + (if a ∈ S then (z : ℝ) - g a else 0) := by
    calc
      _ = ∑ e ∈ S, ((g e : ℝ) + if a = e then (z : ℝ) - g a else 0) := by
        refine sum_congr rfl ?_
        intro e _
        by_cases h : a = e
        · subst e; simp
        · have he : e ≠ a := fun h' => h h'.symm
          rw [Function.update_of_ne he, ite_eq_right h, add_zero]
      _ = _ := by rw [sum_add_distrib, sum_ite_eq]
  unfold IntegralFlow.net
  rw [one, one]
  simp only [mem_filter, mem_univ, true_and]
  ring

private theorem sum_net (src dst : E → X) (g : E → ℝ) (S : Finset X) :
    (∑ x ∈ S, IntegralFlow.net src dst g x) =
      ∑ e, ((if src e ∈ S then g e else 0) - (if dst e ∈ S then g e else 0)) := by
  have each (endpt : E → X) : (∑ x ∈ S, ∑ e with endpt e = x, g e) =
      ∑ e, if endpt e ∈ S then g e else 0 := by
    simp only [sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq]
  simp only [IntegralFlow.net, sum_sub_distrib, each]

private def Certified (src dst : E → X) (cap f : E → ℕ) (s : X) (S : Finset X) : Prop :=
  s ∈ S ∧ ∀ v ∈ S, ∃ g : E → ℕ,
    (∀ e, g e ≤ cap e) ∧ (∀ e, g e ≠ f e → src e ∈ S ∧ dst e ∈ S) ∧
    ∀ x, IntegralFlow.net src dst (fun e => (g e : ℝ)) x =
      IntegralFlow.net src dst (fun e => (f e : ℝ)) x +
        (if s = x then 1 else 0) - (if v = x then 1 else 0)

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
    obtain ⟨g, capacity, support, movement⟩ := h.2 u inside
    have untouched : g a = f a := by
      by_contra ne
      obtain ⟨fromMem, toMem⟩ := support a ne
      rcases step with ⟨_, toEq, _⟩ | ⟨_, fromEq, _⟩
      · exact outside (toEq ▸ toMem)
      · exact outside (fromEq ▸ fromMem)
    obtain ⟨z, hz, effect⟩ : ∃ z : ℕ, z ≤ cap a ∧ ∀ x : X,
        ((if src a = x then (z : ℝ) - g a else 0) -
         (if dst a = x then (z : ℝ) - g a else 0)) =
          (if u = x then 1 else 0) - (if v = x then 1 else 0) := by
      rcases step with ⟨hs, hd, hfree⟩ | ⟨hd, hs, hpos⟩
      · refine ⟨g a + 1, by omega, ?_⟩
        intro x
        simp [hs, hd]
      · refine ⟨g a - 1, Nat.sub_le _ _ |>.trans (capacity a), ?_⟩
        intro x
        have drop : ((g a - 1 : ℕ) : ℝ) - g a = -1 := by
          rw [Nat.cast_sub (show 1 ≤ g a by omega), Nat.cast_one]
          ring
        rw [drop, hs, hd]
        split_ifs <;> ring
    refine ⟨Function.update g a z, ?_, ?_, ?_⟩
    · intro e
      by_cases eq : e = a
      · subst e; simpa only [Function.update_self] using hz
      · simpa only [Function.update_of_ne eq] using capacity e
    · intro e he
      by_cases eq : e = a
      · subst e
        rcases step with ⟨hs, hd, _⟩ | ⟨hd, hs, _⟩ <;> simp [hs, hd, inside]
      · rw [Function.update_of_ne eq] at he
        exact ⟨mem_insert_of_mem (support e he).1, mem_insert_of_mem (support e he).2⟩
    · intro x
      rw [net_update src dst g a z x, effect x, movement x]
      ring
  · obtain ⟨g, capacity, support, movement⟩ := h.2 w old
    exact ⟨g, capacity, fun e he =>
      ⟨mem_insert_of_mem (support e he).1, mem_insert_of_mem (support e he).2⟩, movement⟩

private theorem flow_le_cut (src dst : E → X) {cap f : E → ℕ} {s t : X} {S : Finset X}
    (hs : s ∈ S) (ht : t ∉ S)
    (no_in : ∀ e, dst e = s → cap e = 0)
    (hf : ∀ e, f e ≤ cap e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (∑ e with src e = v, f e) = ∑ e with dst e = v, f e) :
    (∑ e with src e = s, f e) ≤ ∑ e with src e ∈ S ∧ dst e ∉ S, cap e := by
  have hnet_zero (x : X) (hxs : x ≠ s) (hxt : x ≠ t) :
      IntegralFlow.net src dst (fun e => (f e : ℝ)) x = 0 := by
    rw [net_nat, sub_eq_zero]
    exact_mod_cast hbal x hxs hxt
  have hcancel : (∑ x ∈ S, IntegralFlow.net src dst (fun e => (f e : ℝ)) x) =
      IntegralFlow.net src dst (fun e => (f e : ℝ)) s :=
    sum_eq_single_of_mem _ hs fun x hx hxs => hnet_zero x hxs (fun hxt => ht (hxt ▸ hx))
  have hno_in_f : (∑ e with dst e = s, f e) = 0 :=
    sum_eq_zero fun e he => Nat.eq_zero_of_le_zero ((hf e).trans_eq (no_in e (mem_filter.mp he).2))
  have hreal : ((∑ e with src e = s, f e : ℕ) : ℝ) ≤
      ((∑ e with src e ∈ S ∧ dst e ∉ S, cap e : ℕ) : ℝ) := by
    have hnet_s : IntegralFlow.net src dst (fun e => (f e : ℝ)) s =
        ((∑ e with src e = s, f e : ℕ) : ℝ) := by
      rw [net_nat, hno_in_f, Nat.cast_zero, sub_zero]
    rw [← hnet_s, ← hcancel, sum_net, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun e _ => ?_
    by_cases a : src e ∈ S
    · by_cases b : dst e ∈ S
      · simp [a, b]
      · simp only [a, b, ite_true, ite_false, not_false_eq_true, and_self, sub_zero]
        exact_mod_cast hf e
    · by_cases b : dst e ∈ S
      · simp only [a, b, ite_false, ite_true, false_and, zero_sub]
        have : (0 : ℝ) ≤ (f e : ℝ) := Nat.cast_nonneg _
        linarith
      · simp [a, b]
  exact_mod_cast hreal

/-- In a finite directed network with no positive incoming source capacity,
an integral flow attains the capacity of a separating cut. -/
theorem exists_integral_max_flow_with_cut [Fintype X]
    (src dst : E → X) (cap : E → ℕ) (s t : X) (hne : s ≠ t)
    (no_in : ∀ e, dst e = s → cap e = 0) :
    ∃ (f : E → ℕ) (S : Finset X),
      (∀ e, f e ≤ cap e) ∧
      (∀ v, v ≠ s → v ≠ t → (∑ e with src e = v, f e) = ∑ e with dst e = v, f e) ∧
      s ∈ S ∧ t ∉ S ∧
      (∑ e with src e = s, f e) = ∑ e with src e ∈ S ∧ dst e ∉ S, cap e := by
  classical
  obtain ⟨f, hf, hbal_nat, opt⟩ := exists_integral_max_flow_net src dst cap s t hne
  have hbal (x : X) (hxs : x ≠ s) (hxt : x ≠ t) :
      IntegralFlow.net src dst (fun e => (f e : ℝ)) x = 0 := by
    rw [net_nat, sub_eq_zero]
    exact_mod_cast hbal_nat x hxs hxt
  let sets := (univ : Finset X).powerset.filter (Certified src dst cap f s)
  have valid (A : Finset X) : A ∈ sets ↔ Certified src dst cap f s A := by simp [sets]
  have nonempty : sets.Nonempty := by
    refine ⟨{s}, (valid _).mpr ⟨mem_singleton_self _, ?_⟩⟩
    intro v hv
    rw [mem_singleton.mp hv]
    exact ⟨f, hf, fun _ h => (h rfl).elim, fun x => by ring⟩
  obtain ⟨S, hS, maximal⟩ := sets.exists_max_image card nonempty
  have closed {v : X} (outside : v ∉ S) (larger : Certified src dst cap f s (insert v S)) :
      False := by
    have bigger := maximal _ ((valid _).mpr larger)
    rw [card_insert_of_notMem outside] at bigger
    omega
  have cert := (valid _).mp hS
  have ht : t ∉ S := by
    intro mem
    obtain ⟨g, capg, _, movement⟩ := cert.2 t mem
    have bigger := opt (fun e => (g e : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun e => by exact_mod_cast capg e) (by
        intro x hxs hxt
        have hm := movement x
        rw [hbal x hxs hxt, ite_eq_right hxs.symm, ite_eq_right hxt.symm] at hm
        have hzero : IntegralFlow.net src dst (fun e => (g e : ℝ)) x = 0 := by linarith
        exact sub_eq_zero.mp hzero)
    have hms := movement s
    rw [ite_eq_left rfl, ite_eq_right hne.symm] at hms
    have hf_net : (↑(∑ e with src e = s, f e) : ℝ) - ↑(∑ e with dst e = s, f e) =
        IntegralFlow.net src dst (fun e => (f e : ℝ)) s := (net_nat src dst f s).symm
    have hg_net : (∑ e with src e = s, (g e : ℝ)) - (∑ e with dst e = s, (g e : ℝ)) =
        IntegralFlow.net src dst (fun e => (g e : ℝ)) s := rfl
    rw [hf_net, hg_net] at bigger
    linarith
  have out (e : E) (a : src e ∈ S) (b : dst e ∉ S) : f e = cap e := by
    refine (hf e).eq_of_not_lt ?_
    intro h
    exact closed b (cert.extend a b e (.inl ⟨rfl, rfl, h⟩))
  have into (e : E) (a : dst e ∈ S) (b : src e ∉ S) : f e = 0 := by
    by_contra ne
    exact closed b (cert.extend a b e (.inr ⟨rfl, rfl, Nat.pos_of_ne_zero ne⟩))
  refine ⟨f, S, hf, hbal_nat, cert.1, ht, ?_⟩
  have hcancel : (∑ x ∈ S, IntegralFlow.net src dst (fun e => (f e : ℝ)) x) =
      IntegralFlow.net src dst (fun e => (f e : ℝ)) s :=
    sum_eq_single_of_mem _ cert.1 fun x hx hxs => hbal x hxs (fun hxt => ht (hxt ▸ hx))
  have hno_in_f : (∑ e with dst e = s, f e) = 0 :=
    sum_eq_zero fun e he => Nat.eq_zero_of_le_zero ((hf e).trans_eq (no_in e (mem_filter.mp he).2))
  have heq_real : ((∑ e with src e = s, f e : ℕ) : ℝ) =
      ((∑ e with src e ∈ S ∧ dst e ∉ S, cap e : ℕ) : ℝ) := by
    have hnet_s : IntegralFlow.net src dst (fun e => (f e : ℝ)) s =
        ((∑ e with src e = s, f e : ℕ) : ℝ) := by
      rw [net_nat, hno_in_f, Nat.cast_zero, sub_zero]
    rw [← hnet_s, ← hcancel, sum_net, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases a : src e ∈ S
    · by_cases b : dst e ∈ S
      · simp [a, b]
      · simp [a, b, out e a b]
    · by_cases b : dst e ∈ S
      · simp [a, b, into e b a]
      · simp [a, b]
  exact_mod_cast heq_real

end LinearFlowCut

/-! ### Rank-prefix flow network, residual low-path peeling, and recursive stage lemma -/

variable {V : Type u} [Fintype V] [LinearOrder V]

namespace RankPrefix

open LinearFlowCut

/-- The smaller of the two subset vertices joined by a ranking edge. -/
def gapBottomLin (e : V × Finset V) : Finset V := e.2.erase e.1

private noncomputable def hitScoreLin (E : Set (Equiv.Perm V)) (r : Equiv.Perm V) : ℕ :=
  if r ∈ E then 1 else 0

/-- The edge sum over a lower endpoint is the outgoing ranking flow. -/
theorem sum_from_gap_lin (w : V → Finset V → ℕ)
    (zero : ∀ i A, i ∉ A → w i A = 0) (A : Finset V) :
    (∑ e with gapBottomLin e = A, w e.1 e.2) = rankFlowOutgoing w A := by
  rw [sum_filter, Fintype.sum_prod_type, rankFlowOutgoing, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [gapBottomLin]
  by_cases hi : i ∈ A
  · have ne (B : Finset V) : B.erase i ≠ A := fun h => notMem_erase i B (h.symm ▸ hi)
    simp [ne, hi]
  rw [ite_eq_left hi, sum_eq_single (insert i A)]
  · simp [erase_insert hi]
  · intro B _ ne
    by_cases hin : i ∈ B
    · exact ite_eq_right fun eq => ne ((insert_erase hin).symm.trans (congrArg (insert i) eq))
    simp [zero i B hin]
  · simp

/-- The edge sum over an upper endpoint is the incoming ranking flow. -/
theorem sum_into_gap_lin (w : V → Finset V → ℕ) (A : Finset V) :
    (∑ e : V × Finset V with e.2 = A, w e.1 e.2) = ∑ i, w i A := by
  simp [sum_filter, Fintype.sum_prod_type]

/-- Conservation at each internal subset and zero invalid edges determine
an integral ranking flow of the source value. -/
theorem rebuild_gap_lin (m : V × Finset V → ℕ)
    (zero : ∀ i A, i ∉ A → m (i, A) = 0)
    (bal : ∀ A, A ≠ ∅ → A ≠ univ →
      (∑ e with gapBottomLin e = A, m e) = ∑ e with e.2 = A, m e) :
    IntegralRankFlow (fun i A => m (i, A)) (∑ e with gapBottomLin e = ∅, m e) := by
  let outgoing (A : Finset V) := ∑ e with gapBottomLin e = A, m e
  let incoming (A : Finset V) := ∑ e with e.2 = A, m e
  have internal (A : Finset V) (ha : A ≠ univ) :
      incoming A + (if A = ∅ then outgoing ∅ else 0) = outgoing A := by
    by_cases hz : A = ∅
    · subst A
      have h : incoming ∅ = 0 := by
        unfold incoming
        apply sum_eq_zero
        intro e he
        exact zero e.1 e.2 (by rw [(mem_filter.mp he).2]; simp)
      simp [h]
    simp [hz, show incoming A = outgoing A from (bal A hz ha).symm]
  refine ⟨zero, ?_⟩
  intro A
  rw [← sum_into_gap_lin (fun i A => m (i, A)) A,
    ← sum_from_gap_lin (fun i A => m (i, A)) zero]
  change incoming A + (if A = ∅ then outgoing ∅ else 0) =
    outgoing A + (if A = univ then outgoing ∅ else 0)
  by_cases h : A = univ
  · subst A
    have total : (∑ B, (incoming B + (if B = ∅ then outgoing ∅ else 0))) =
        (∑ B, outgoing B) + outgoing ∅ := by
      have hi : (∑ B, incoming B) = ∑ e, m e :=
        sum_fiberwise_of_maps_to (g := Prod.snd) (fun _ _ => mem_univ _) m
      have ho : (∑ B, outgoing B) = ∑ e, m e :=
        sum_fiberwise_of_maps_to (g := gapBottomLin) (fun _ _ => mem_univ _) m
      rw [sum_add_distrib, hi, ho]
      simp
    rw [← sum_erase_add univ _ (mem_univ univ),
      ← sum_erase_add univ outgoing (mem_univ univ)] at total
    have other : (∑ B ∈ univ.erase (univ : Finset V),
        (incoming B + (if B = ∅ then outgoing ∅ else 0))) =
        ∑ B ∈ univ.erase (univ : Finset V), outgoing B :=
      sum_congr rfl fun B hB => internal B (mem_erase.mp hB).1
    rw [other, add_assoc] at total
    rw [ite_eq_left rfl]
    exact Nat.add_left_cancel total
  rw [ite_eq_right h, add_zero]
  exact internal A h

private theorem sample_flow_gap_lin {K : ℕ} (T : Finset (Fin K)) (s : Fin K → Equiv.Perm V) :
    IntegralRankFlow (fun i A => ∑ x ∈ T, rankPathEdge (s x) i A) T.card := by
  constructor
  · intro i A hi
    exact sum_eq_zero fun x _ => (rankPathEdge_integralFlow (s x)).zero_of_notMem i A hi
  intro A
  have eq := sum_congr (s₁ := T) rfl (fun x _ => (rankPathEdge_integralFlow (s x)).balance A)
  simp only [sum_add_distrib] at eq
  rw [sum_comm, rankFlowOutgoing, sum_comm (s := univ.filter (· ∉ A))]
  simpa only [rankFlowOutgoing, sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero] using eq

variable {n K : ℕ} {f : V → Finset V → ℕ} {E : Set (Equiv.Perm V)}
  {ok : V → Finset V → Prop}

variable [Nonempty V]

/-- Greedily strip copies of a successful ranking `r` up to `L` times, tracking
exact remaining total flow `m + d = n`. -/
private theorem exhaust_until_lin_cps (flow : IntegralRankFlow f n)
    (r : Equiv.Perm V) (hit : r ∈ E) (L : ℕ) (Q : ℕ → Prop)
    (reached : ∀ {m : ℕ} {h : V → Finset V → ℕ},
      IntegralRankFlow h m → m + L = n →
      (∀ i A, h i A + L * rankPathEdge r i A = f i A) →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ x, rankPathEdge (g x) i A) = h i A) ∧
        ((∀ i, 0 < h i (rankLowerSet r i)) → ∃ x, x.val = 0 ∧ g x = r) ∧
        Q (L + ∑ x, hitScoreLin E (g x)))
    (stopped : ∀ (d : ℕ), d < L → ∀ {m : ℕ} {h : V → Finset V → ℕ},
      IntegralRankFlow h m → m + d = n →
      (∀ i A, h i A + d * rankPathEdge r i A = f i A) →
      (∃ i, h i (rankLowerSet r i) = 0) →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ x, rankPathEdge (g x) i A) = h i A) ∧
        Q (d + ∑ x, hitScoreLin E (g x))) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧
      ((∀ i, 0 < f i (rankLowerSet r i)) → ∃ x, x.val = 0 ∧ g x = r) ∧
      Q (∑ x, hitScoreLin E (g x)) := by
  induction L generalizing n f Q with
  | zero =>
    obtain ⟨g, hg, edges, pref, hQ⟩ := reached flow (by omega) (fun _ _ => by simp)
    exact ⟨g, hg, edges, pref, by simpa using hQ⟩
  | succ L ih =>
    by_cases active : ∀ i, 0 < f i (rankLowerSet r i)
    · cases n with
      | zero =>
        obtain ⟨i⟩ := ‹Nonempty V›
        have := active i
        rw [rank_flow_value_zero _ flow _ _] at this
        omega
      | succ n =>
        obtain ⟨rest, rf, split⟩ := flow.take_path r active
        obtain ⟨g, hg, edges, pref, hQ⟩ := ih rf (fun k => Q (1 + k))
          (fun hf hmeq sub => by
            obtain ⟨g', hg', edges', pref', hQ'⟩ := reached hf (by omega) (fun i A => by
              rw [add_mul, one_mul, ← add_assoc, sub, split])
            exact ⟨g', hg', edges', pref', by
              rwa [show 1 + (L + ∑ x, hitScoreLin E (g' x)) =
                L + 1 + ∑ x, hitScoreLin E (g' x) by omega]⟩)
          (fun d hd m h hf hmeq sub stop => by
            obtain ⟨g', hg', edges', hQ'⟩ := stopped (d + 1) (by omega) hf (by omega) (fun i A => by
              rw [add_mul, one_mul, ← add_assoc, sub, split]) stop
            exact ⟨g', hg', edges', by
              rwa [show 1 + (d + ∑ x, hitScoreLin E (g' x)) =
                d + 1 + ∑ x, hitScoreLin E (g' x) by omega]⟩)
        refine ⟨Fin.cons r g, .cons r hg ?_, ?_, fun _ => ⟨0, rfl, by simp⟩, ?_⟩
        · simpa only [edges] using pref
        · intro i A
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, edges]
          rw [add_comm, split]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, show hitScoreLin E r = 1 by simp [hitScoreLin, hit]]
        exact hQ
    · have stop : ∃ i, f i (rankLowerSet r i) = 0 := by
        push Not at active
        obtain ⟨i, hi⟩ := active
        exact ⟨i, by omega⟩
      obtain ⟨g, hg, edges, hQ⟩ :=
        stopped 0 (Nat.zero_lt_succ _) flow (by omega) (fun _ _ => by simp) stop
      exact ⟨g, hg, edges, fun h => (active h).elim, by simpa using hQ⟩

private noncomputable def maxFlowValLin (cap : V × Finset V → ℕ) : ℕ :=
  if h : ∀ i A, i ∉ A → cap (i, A) = 0 then
    let m := (exists_integral_max_flow.{u, u} gapBottomLin Prod.snd cap ∅ univ
      univ_nonempty.ne_empty.symm (fun e he => h e.1 e.2 (by rw [show e.2 = ∅ from he]; simp))).choose
    ∑ e with gapBottomLin e = ∅, m e
  else 0

private theorem maxFlowValLin_exists_flow {cap : V × Finset V → ℕ}
    (hcap : ∀ i A, i ∉ A → cap (i, A) = 0) :
    ∃ m : V × Finset V → ℕ,
      (∀ e, m e ≤ cap e) ∧
      (∀ A, A ≠ ∅ → A ≠ univ →
        (∑ e with gapBottomLin e = A, m e) = ∑ e with e.2 = A, m e) ∧
      (∑ e with gapBottomLin e = ∅, m e) = maxFlowValLin cap := by
  simp only [maxFlowValLin, dite_eq_left hcap]
  have hspec := (exists_integral_max_flow.{u, u} gapBottomLin Prod.snd cap ∅ univ
    univ_nonempty.ne_empty.symm
    (fun e he => hcap e.1 e.2 (by rw [show e.2 = ∅ from he]; simp))).choose_spec
  exact ⟨_, hspec.1, hspec.2.1, rfl⟩

private theorem le_maxFlowValLin_of_real_flow {cap : V × Finset V → ℕ}
    (hcap : ∀ i A, i ∉ A → cap (i, A) = 0)
    (g : V × Finset V → ℝ) (hg0 : ∀ e, 0 ≤ g e) (hgc : ∀ e, g e ≤ cap e)
    (hbal : ∀ A, A ≠ ∅ → A ≠ univ →
      (∑ e with gapBottomLin e = A, g e) = ∑ e with e.2 = A, g e) :
    (∑ e with gapBottomLin e = ∅, g e) ≤ (maxFlowValLin cap : ℝ) := by
  simp only [maxFlowValLin, dite_eq_left hcap]
  have hspec := (exists_integral_max_flow.{u, u} gapBottomLin Prod.snd cap ∅ univ
    univ_nonempty.ne_empty.symm
    (fun e he => hcap e.1 e.2 (by rw [show e.2 = ∅ from he]; simp))).choose_spec
  exact hspec.2.2 g hg0 hgc hbal

private theorem le_maxFlowValLin_of_rankFlow {cap : V × Finset V → ℕ}
    (hcap : ∀ i A, i ∉ A → cap (i, A) = 0)
    {w : V → Finset V → ℕ} {val : ℕ} (wflow : IntegralRankFlow w val)
    (hwc : ∀ e, w e.1 e.2 ≤ cap e) :
    val ≤ maxFlowValLin cap := by
  have hreal := le_maxFlowValLin_of_real_flow hcap (fun e => (w e.1 e.2 : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun e => by exact_mod_cast hwc e) (by
      intro A hs ht
      have eq := wflow.balance A
      rw [ite_eq_right hs, ite_eq_right ht, add_zero, add_zero] at eq
      rw [← Nat.cast_sum, ← Nat.cast_sum, sum_into_gap_lin,
        sum_from_gap_lin w wflow.zero_of_notMem, eq])
  have src := wflow.balance ∅
  have no_in : (∑ i, w i ∅) = 0 :=
    sum_eq_zero fun i _ => wflow.zero_of_notMem i _ (notMem_empty i)
  have ne : (∅ : Finset V) ≠ univ := univ_nonempty.ne_empty.symm
  rw [no_in, ite_eq_left rfl, ite_eq_right ne, zero_add, add_zero] at src
  rw [← Nat.cast_sum, sum_from_gap_lin w wflow.zero_of_notMem, ← src] at hreal
  exact_mod_cast hreal

private theorem maxFlowValLin_le_cut {cap : V × Finset V → ℕ}
    (hcap : ∀ i A, i ∉ A → cap (i, A) = 0)
    {S : Finset (Finset V)} (hs : (∅ : Finset V) ∈ S) (ht : (univ : Finset V) ∉ S) :
    maxFlowValLin cap ≤ ∑ e with gapBottomLin e ∈ S ∧ e.2 ∉ S, cap e := by
  obtain ⟨m, hmle, hmbal, hmeq⟩ := maxFlowValLin_exists_flow hcap
  rw [← hmeq]
  exact flow_le_cut gapBottomLin Prod.snd hs ht
    (fun e he => hcap e.1 e.2 (by rw [show e.2 = ∅ from he]; simp)) hmle hmbal

/-- All allowed edges of `f` (load ≥ 0 on `ok` edges with `i ∈ A`). -/
private noncomputable def capAllLin (ok : V → Finset V → Prop) (f : V → Finset V → ℕ)
    (e : V × Finset V) : ℕ :=
  if ok e.1 e.2 ∧ e.1 ∈ e.2 then f e.1 e.2 else 0

omit [Fintype V] [Nonempty V] in
private theorem capAllLin_zero (ok : V → Finset V → Prop) (f : V → Finset V → ℕ)
    (i : V) (A : Finset V) (hi : i ∉ A) : capAllLin ok f (i, A) = 0 := by
  simp [capAllLin, hi]

/-- Scaling an integral flow gives a feasible real flow whenever the
scaled capacities fit. -/
private theorem scale_maxFlowValLin {c a : V × Finset V → ℕ}
    (hc : ∀ i A, i ∉ A → c (i, A) = 0)
    (ha : ∀ i A, i ∉ A → a (i, A) = 0)
    {t : ℝ} (ht : 0 ≤ t) (hca : ∀ e, t * (c e : ℝ) ≤ (a e : ℝ)) :
    t * (maxFlowValLin c : ℝ) ≤ (maxFlowValLin a : ℝ) := by
  obtain ⟨m, hm, bal, eq⟩ := maxFlowValLin_exists_flow hc
  have hflow := le_maxFlowValLin_of_real_flow ha (fun e => t * (m e : ℝ))
    (fun _ => by positivity)
    (fun e => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm e)) ht).trans (hca e))
    (fun A hs ht' => by rw [← mul_sum, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, bal A hs ht'])
  rwa [← mul_sum, ← Nat.cast_sum, eq] at hflow

private noncomputable def roundedProfile (c : V × Finset V → ℕ) (y : ℝ) : ℝ :=
  y * (maxFlowValLin (fun e => ⌊(c e : ℝ) / y⌋₊) : ℝ)

omit [Fintype V] [Nonempty V] [LinearOrder V] in
private theorem rounded_zero {c : V × Finset V → ℕ}
    (hc : ∀ i A, i ∉ A → c (i, A) = 0) (y : ℝ) :
    ∀ i A, i ∉ A → ⌊(c (i, A) : ℝ) / y⌋₊ = 0 := by
  intro i A hi
  simp [hc i A hi]

private theorem rounded_bounds {c : V × Finset V → ℕ}
    (hc : ∀ i A, i ∉ A → c (i, A) = 0) (y : ℝ) (hy : 0 < y) :
    (1 - y) * (maxFlowValLin c : ℝ) ≤ roundedProfile c y ∧
    roundedProfile c y ≤ (maxFlowValLin c : ℝ) := by
  unfold roundedProfile
  constructor
  · by_cases hy1 : y ≤ 1
    · have h := scale_maxFlowValLin (a := fun e => ⌊(c e : ℝ) / y⌋₊) hc (rounded_zero hc y)
        (div_nonneg (sub_nonneg.mpr hy1) hy.le) (fun e => by
          rw [div_mul_eq_mul_div]
          by_cases h0 : c e = 0
          · simp [h0]
          have h1 : (1 : ℝ) ≤ (c e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          have hs := Nat.lt_floor_add_one ((c e : ℝ) / y)
          rw [div_lt_iff₀ hy] at hs
          rw [div_le_iff₀ hy]
          nlinarith)
      rw [div_mul_eq_mul_div, div_le_iff₀ hy, mul_comm _ y] at h
      exact h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
        (by positivity)
  · exact scale_maxFlowValLin (rounded_zero hc y) hc hy.le (fun e => by
      rw [mul_comm, ← le_div_iff₀ hy]
      exact Nat.floor_le (by positivity))

private theorem rounded_vanish {c : V × Finset V → ℕ}
    (hc : ∀ i A, i ∉ A → c (i, A) = 0) (y : ℝ) (hy : (maxFlowValLin c : ℝ) < y) :
    roundedProfile c y = 0 := by
  have hy0 : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg _) hy
  have h := (rounded_bounds hc y hy0).2.trans_lt hy
  unfold roundedProfile at h ⊢
  have hz := (mul_lt_mul_iff_right₀ hy0).mp (by simpa using h :
    y * (maxFlowValLin (fun e => ⌊(c e : ℝ) / y⌋₊) : ℝ) < y * 1)
  have hn : maxFlowValLin (fun e => ⌊(c e : ℝ) / y⌋₊) < 1 := by exact_mod_cast hz
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn), Nat.cast_zero, mul_zero]

private theorem rounded_exact {c : V × Finset V → ℕ}
    (hc : ∀ i A, i ∉ A → c (i, A) = 0) (n : ℕ) (hn : 0 < n) :
    roundedProfile c (1 / (n : ℝ)) = (maxFlowValLin c : ℝ) := by
  refine le_antisymm (rounded_bounds hc _ (by positivity)).2 ?_
  have hp : (0 : ℝ) < n := by positivity
  have hs := scale_maxFlowValLin (a := fun e => ⌊(c e : ℝ) / (1 / (n : ℝ))⌋₊)
      hc (rounded_zero hc (1 / (n : ℝ))) hp.le (fun e => by
    rw [one_div, div_inv_eq_mul, mul_comm, ← Nat.cast_mul, Nat.floor_natCast])
  unfold roundedProfile
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  simpa only [one_div] using hs

/-- A family of successful paths with prescribed bottlenecks can be greedily
exhausted in any order if their combined usage fits. Saturation of the
witness edge on each path guarantees exact extraction. -/
private theorem strip_bottlenecks {R : ℕ} (a : Fin R → Equiv.Perm V) (d : Fin R → ℕ)
    (hit : ∀ y, a y ∈ E) (T : Finset (Fin R))
    (flow : IntegralRankFlow f n)
    (attain : ∀ y ∈ T, ∃ i, f i (rankLowerSet (a y) i) ≤ d y)
    (cover : ∀ i A, (∑ y ∈ T, d y * rankPathEdge (a y) i A) ≤ f i A)
    (Q : ℕ → Prop)
    (cont : ∀ {m : ℕ} {f' : V → Finset V → ℕ},
      IntegralRankFlow f' m → m + ∑ y ∈ T, d y = n →
      (∀ i A, f' i A + ∑ y ∈ T, d y * rankPathEdge (a y) i A = f i A) →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ z, rankPathEdge (g z) i A) = f' i A) ∧
        Q ((∑ y ∈ T, d y) + ∑ z, hitScoreLin E (g z))) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ z, rankPathEdge (g z) i A) = f i A) ∧ Q (∑ z, hitScoreLin E (g z)) := by
  induction T using Finset.induction_on generalizing n f Q with
  | empty =>
    simpa only [sum_empty, zero_add] using cont flow (by simp) (by simp)
  | @insert y T hy ih =>
    obtain ⟨i, hi⟩ := attain y (mem_insert_self y T)
    obtain ⟨g, hg, edges, _, enough⟩ :=
      exhaust_until_lin_cps flow (a y) (hit y) (d y + 1) Q
        (fun hf _ sub => by
          have hs := sub i (rankLowerSet (a y) i)
          rw [show rankPathEdge (a y) i _ = 1 from ite_eq_left rfl, mul_one] at hs
          omega)
        (fun k hk m f' flow' hm sub stop => by
          obtain ⟨b, hb⟩ := stop
          have hle := cover b (rankLowerSet (a y) b)
          have hb' := sub b (rankLowerSet (a y) b)
          rw [sum_insert hy, show rankPathEdge (a y) b _ = 1 from ite_eq_left rfl, mul_one] at hle
          rw [hb, show rankPathEdge (a y) b _ = 1 from ite_eq_left rfl, mul_one] at hb'
          have hk_eq : k = d y := by omega
          subst k
          refine ih flow' ?_ ?_ (fun l => Q (d y + l)) ?_
          · intro z hz
            obtain ⟨j, hj⟩ := attain z (mem_insert_of_mem hz)
            exact ⟨j, by have := sub j (rankLowerSet (a z) j); omega⟩
          · intro j A
            have h := cover j A
            rw [sum_insert hy] at h
            have := sub j A
            omega
          · intro l f'' flow'' hl split
            obtain ⟨g, hg, edges, hQ⟩ := cont flow'' (by rw [sum_insert hy]; omega) (by
              intro j A
              rw [sum_insert hy]
              have := sub j A
              have := split j A
              omega)
            rw [sum_insert hy, add_assoc] at hQ
            exact ⟨g, hg, edges, hQ⟩)
    exact ⟨g, hg, edges, enough⟩

/-- Removed flow and reserves on the low paths, the untouched high paths and
rescaled rounded flows fit simultaneously on each edge. -/
private theorem mixture_edge (h u : ℝ) (hh : 0 < h) (hu : 0 < u)
    (J : Finset ℕ) (w s : ℕ → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j ∧ u < s j)
    (hws : (∑ j ∈ J, w j) ≤ 1 - u)
    (hbudget : ∀ t : ℝ, u ≤ t → t < 1 →
      (∑ j ∈ J, w j * (s j * (⌊t / s j⌋₊ : ℝ))) ≤ t - u)
    (c p r : ℕ) (D : ℝ)
    (hp : p ≤ ⌊(c : ℝ) / h⌋₊)
    (hpr : p + r ≤ max 1 ⌊(c : ℝ) / h⌋₊)
    (hD : D ≤ (c : ℝ) * r) (hDu : D ≤ u * h * (r : ℝ)) :
    D + ((1 - ∑ j ∈ J, w j) * (h * (p : ℝ)) +
      ∑ j ∈ J, w j * ((s j * h) * (⌊(c : ℝ) / (s j * h)⌋₊ : ℝ))) ≤ (c : ℝ) := by
  have hwpos : 0 ≤ 1 - ∑ j ∈ J, w j := by linarith
  by_cases hc : h ≤ (c : ℝ)
  · have hfl : 1 ≤ ⌊(c : ℝ) / h⌋₊ := Nat.le_floor (by simpa [one_le_div hh] using hc)
    rw [max_eq_right hfl] at hpr
    have hscaled : ((p : ℝ) + r) * h ≤ (c : ℝ) := by
      rw [← le_div_iff₀ hh, ← Nat.cast_add]
      exact (Nat.cast_le.mpr hpr).trans (Nat.floor_le (by positivity))
    have hmix : (∑ j ∈ J, w j * ((s j * h) * (⌊(c : ℝ) / (s j * h)⌋₊ : ℝ))) ≤
        (∑ j ∈ J, w j) * c := by
      rw [sum_mul]
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj).1
      have hsj : 0 < s j := hu.trans (hw j hj).2
      rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < s j * h)]
      exact Nat.floor_le (by positivity)
    have hmu := mul_le_mul_of_nonneg_right
      (show u ≤ 1 - ∑ j ∈ J, w j by linarith) (by positivity : 0 ≤ h * (r : ℝ))
    linarith only [hmix, hDu, hmu, mul_le_mul_of_nonneg_left hscaled hwpos]
  push Not at hc
  have hfl : ⌊(c : ℝ) / h⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hh).mpr hc)
  rw [hfl, max_eq_left (Nat.zero_le 1)] at hpr
  have hp0 : p = 0 := by omega
  have hr : (r : ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
  rw [hp0, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  by_cases hlo : (c : ℝ) / h < u
  · have hz : ∀ j ∈ J, ⌊(c : ℝ) / (s j * h)⌋₊ = 0 := by
      intro j hj
      have hsj : 0 < s j := hu.trans (hw j hj).2
      exact Nat.floor_eq_zero.mpr ((div_lt_one (by positivity : 0 < s j * h)).mpr
        ((div_lt_iff₀ hh).mp (hlo.trans (hw j hj).2)))
    rw [sum_eq_zero (fun j hj => by rw [hz j hj, Nat.cast_zero, mul_zero, mul_zero]), add_zero]
    exact hD.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hr)
  push Not at hlo
  have hmix := mul_le_mul_of_nonneg_right (hbudget _ hlo ((div_lt_one hh).mpr hc)) hh.le
  rw [sum_mul, sub_mul, div_mul_cancel₀ _ hh.ne'] at hmix
  have hmix' : (∑ j ∈ J, w j * ((s j * h) * (⌊(c : ℝ) / (s j * h)⌋₊ : ℝ))) ≤
      (c : ℝ) - u * h := by
    refine le_trans (le_of_eq (sum_congr rfl (fun j _ => ?_))) hmix
    rw [div_div, mul_comm h (s j)]
    ring
  linarith only [hmix', hDu, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ u * h)]

/-- Combine unselected low paths, high paths and rounded flows by testing one minimum
cut of the residual network. -/
private theorem mixture_value {c c' : V × Finset V → ℕ}
    (hc : ∀ i A, i ∉ A → c (i, A) = 0) (hc' : ∀ i A, i ∉ A → c' (i, A) = 0)
    {p : V → Finset V → ℕ} {H : ℕ} (hp : IntegralRankFlow p H)
    {q : V → Finset V → ℕ} {Z : ℕ} (hq : IntegralRankFlow q Z)
    (v : ℝ) (hv : 0 ≤ v)
    (h : ℝ) (hh : 0 < h) (J : Finset ℕ) (w s : ℕ → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j ∧ 0 < s j)
    (hws : (∑ j ∈ J, w j) ≤ 1)
    (fit : ∀ e : V × Finset V, v * (q e.1 e.2 : ℝ) + ((1 - ∑ j ∈ J, w j) * (h * (p e.1 e.2 : ℝ)) +
      (∑ j ∈ J, w j * ((s j * h) * (⌊(c e : ℝ) / (s j * h)⌋₊ : ℝ)))) ≤ (c' e : ℝ)) :
    v * (Z : ℝ) + ((1 - ∑ j ∈ J, w j) * (h * (H : ℝ)) +
      (∑ j ∈ J, w j * roundedProfile c (s j * h))) ≤ (maxFlowValLin c' : ℝ) := by
  obtain ⟨m, S, hm, hbal, hs, ht, eq⟩ :=
    exists_integral_max_flow_with_cut.{u, u} gapBottomLin Prod.snd c' ∅ univ
      univ_nonempty.ne_empty.symm
      (fun e he => hc' e.1 e.2 (by rw [show e.2 = ∅ from he]; simp))
  let T := (univ : Finset (V × Finset V)).filter (fun e => gapBottomLin e ∈ S ∧ e.2 ∉ S)
  have hcut : (∑ e ∈ T, (c' e : ℝ)) ≤ (maxFlowValLin c' : ℝ) := by
    have hmflow := rebuild_gap_lin m (fun i A hi =>
      Nat.eq_zero_of_le_zero ((hm (i, A)).trans_eq (hc' i A hi))) hbal
    rw [← Nat.cast_sum, ← eq]
    exact Nat.cast_le.mpr (le_maxFlowValLin_of_rankFlow hc' hmflow hm)
  have along {p : V → Finset V → ℕ} {H : ℕ} (hp : IntegralRankFlow p H) : (H : ℝ) ≤ ∑ e ∈ T, (p e.1 e.2 : ℝ) := by
    have hp0 : ∀ i A, i ∉ A → (fun e : V × Finset V => p e.1 e.2) (i, A) = 0 :=
      hp.zero_of_notMem
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((le_maxFlowValLin_of_rankFlow
      (cap := fun e => p e.1 e.2) hp0 hp (fun _ => le_rfl)).trans
        (maxFlowValLin_le_cut hp0 hs ht))
  have hmix := (sum_le_sum (s := T) fun e _ => fit e).trans hcut
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm] at hmix
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (along hq) hv) (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (along hp) hh.le) (sub_nonneg.mpr hws))
    (sum_le_sum (fun j hj => ?_)))) hmix
  rw [← mul_sum, ← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (maxFlowValLin_le_cut (rounded_zero hc _) hs ht))
    (mul_nonneg (hw j hj).2.le hh.le)) (hw j hj).1

/-- A selected subset of paths of prescribed positive widths carries
that many successes. The minimum-cut bound pays for the remaining
contribution, by induction if any path was used. -/
private theorem charge_mixture
    (flow : IntegralRankFlow f n) (M : ℝ)
    (ih : ∀ m < n, ∀ {f' : V → Finset V → ℕ}, IntegralRankFlow f' m →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ z, rankPathEdge (g z) i A) = f' i A) ∧
        maxFlowValLin (capAllLin ok f') ≤ M * ((∑ z, hitScoreLin E (g z) : ℕ) : ℝ))
    (U : ℕ) (hU_eq : U = maxFlowValLin (capAllLin ok f))
    (hJ_lt : ∀ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g →
      (∀ i A, (∑ z, rankPathEdge (g z) i A) = f i A) → M * ((∑ z, hitScoreLin E (g z) : ℕ) : ℝ) < U)
    {R : ℕ} (a : Fin R → Equiv.Perm V) (d : Fin R → ℕ) (hit : ∀ y, a y ∈ E)
    (P : Finset (Fin R)) (hd : ∀ y ∈ P, 0 < d y)
    (attain : ∀ y ∈ P, ∃ i, f i (rankLowerSet (a y) i) ≤ d y)
    {p : V → Finset V → ℕ} {H : ℕ} (hp : IntegralRankFlow p H)
    {q : V → Finset V → ℕ} {Z : ℕ} (hq : IntegralRankFlow q Z)
    (v : ℝ) (hv : 0 ≤ v)
    (h : ℝ) (hh : 0 < h) (J : Finset ℕ) (w s : ℕ → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j ∧ 0 < s j)
    (hws : (∑ j ∈ J, w j) ≤ 1)
    (fit : ∀ e : V × Finset V, ((∑ y ∈ P, d y * rankPathEdge (a y) e.1 e.2 : ℕ) : ℝ) +
      (v * (q e.1 e.2 : ℝ) + ((1 - ∑ j ∈ J, w j) * (h * (p e.1 e.2 : ℝ)) +
      (∑ j ∈ J, w j * ((s j * h) * (⌊(capAllLin ok f e : ℝ) / (s j * h)⌋₊ : ℝ))))) ≤
        (capAllLin ok f e : ℝ)) :
    M * ((∑ y ∈ P, d y : ℕ) : ℝ) +
    (v * (Z : ℝ) + ((1 - ∑ j ∈ J, w j) * (h * (H : ℝ)) +
      ∑ j ∈ J, w j * roundedProfile (capAllLin ok f) (s j * h))) ≤ (U : ℝ) := by
  let value := v * (Z : ℝ) + ((1 - ∑ j ∈ J, w j) * (h * (H : ℝ)) +
      ∑ j ∈ J, w j * roundedProfile (capAllLin ok f) (s j * h))
  have residual (f' : V → Finset V → ℕ)
      (split : ∀ i A, f' i A + ∑ y ∈ P, d y * rankPathEdge (a y) i A = f i A) :
      value ≤ (maxFlowValLin (capAllLin ok f') : ℝ) := by
    refine mixture_value (capAllLin_zero ok f) (capAllLin_zero ok f') hp hq v hv h hh J w s hw hws ?_
    intro e
    have hfit := fit e
    have hs : (capAllLin ok f e : ℝ) ≤ (capAllLin ok f' e : ℝ) +
        ((∑ y ∈ P, d y * rankPathEdge (a y) e.1 e.2 : ℕ) : ℝ) := by
      unfold capAllLin
      split_ifs
      · exact_mod_cast (split e.1 e.2).symm.le
      · rw [Nat.cast_zero, zero_add]
        exact Nat.cast_nonneg _
    linarith only [hfit, hs]
  rcases P.eq_empty_or_nonempty with hP | hP
  · have hval := residual f (by simp [hP])
    simpa only [hP, sum_empty, Nat.cast_zero, mul_zero, zero_add, hU_eq] using hval
  have hsum := sum_pos hd hP
  have cover (i : V) (A : Finset V) :
      (∑ y ∈ P, d y * rankPathEdge (a y) i A) ≤ f i A := by
    have hfit := fit (i, A)
    have hlt : 0 ≤ 1 - ∑ j ∈ J, w j := sub_nonneg.mpr hws
    have hvle := le_trans (le_add_of_nonneg_right (add_nonneg
      (mul_nonneg hv (Nat.cast_nonneg _)) (add_nonneg
      (mul_nonneg hlt (by positivity : 0 ≤ h * (p i A : ℝ)))
      (sum_nonneg (s := J) (fun j hj => mul_nonneg (hw j hj).1
        (mul_nonneg (mul_nonneg (hw j hj).2.le hh.le) (Nat.cast_nonneg _))))))) hfit
    exact (Nat.cast_le.mp hvle).trans (by unfold capAllLin; split <;> simp)
  obtain ⟨g, hg, edges, hval⟩ := strip_bottlenecks a d hit P flow attain cover
    (fun score => M * ((∑ y ∈ P, d y : ℕ) : ℝ) + value ≤ M * score)
    (fun {m f'} f_flow hm split => by
      obtain ⟨g, hg, edges, hscore⟩ := ih m (by omega) f_flow
      refine ⟨g, hg, edges, ?_⟩
      rw [Nat.cast_add, mul_add]
      exact add_le_add le_rfl ((residual f' split).trans hscore))
  exact hval.trans (hJ_lt g hg edges).le

/-- A cutoff selects all paths whose relative bottleneck is small.
The remaining flow carries a convex combination of high paths and
rounded flows at a finite family of scales. -/
def RoundedStage {X : Type*} (c : X → ℕ) (F : ℝ → ℝ) (U b : ℝ) (M : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ (T : Finset X) (a : X → ℕ) (R : ℕ),
    R = ∑ e ∈ T, a e ∧
    (∀ e, h / b ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e) ∧
    (∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ)) ∧
    ∃ (L : Finset (Fin R)) (z : Fin R → ℝ) (W : ℝ),
      W ≤ F h ∧ W + h * L.card = h * R ∧
      (∀ i ∈ L, 1 / b ≤ z i ∧ z i ≤ 1) ∧
      ∀ (u : ℝ) (J : Finset ℕ) (w s : ℕ → ℝ), 1 / b ≤ u → u ≤ 1 →
        (∀ j ∈ J, 0 ≤ w j ∧ u < s j) → (∑ j ∈ J, w j) ≤ 1 - u →
        (∀ t : ℝ, u ≤ t → t < 1 →
          (∑ j ∈ J, w j * (s j * (⌊t / s j⌋₊ : ℝ))) ≤ t - u) →
        M * (h * ∑ i ∈ L with z i ≤ u, z i) +
          ((1 - ∑ j ∈ J, w j) * W + ∑ j ∈ J, w j * F (s j * h)) ≤ U

/-- Every low path wider than the extraction cutoff keeps the cutoff
amount in the residual flow along with the high paths and rounded flows. -/
def ReserveStage {X : Type*} (c : X → ℕ) (F : ℝ → ℝ) (U b : ℝ) (M : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ (T : Finset X) (a : X → ℕ) (R : ℕ),
    R = ∑ e ∈ T, a e ∧
    (∀ e, h / b ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e) ∧
    (∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ)) ∧
    ∃ (L : Finset (Fin R)) (z : Fin R → ℝ) (W : ℝ),
      W ≤ F h ∧ W + h * L.card = h * R ∧
      (∀ i ∈ L, 1 / b ≤ z i ∧ z i ≤ 1) ∧
      ∀ (u : ℝ) (J : Finset ℕ) (w s : ℕ → ℝ), 1 / b ≤ u → u ≤ 1 →
        (∀ j ∈ J, 0 ≤ w j ∧ u < s j) → (∑ j ∈ J, w j) ≤ 1 - u →
        (∀ t : ℝ, u ≤ t → t < 1 →
          (∑ j ∈ J, w j * (s j * (⌊t / s j⌋₊ : ℝ))) ≤ t - u) →
        M * (h * ∑ i ∈ L with z i ≤ u, z i) +
          (u * h * ((L.filter fun i => ¬ z i ≤ u).card : ℝ) +
           ((1 - ∑ j ∈ J, w j) * W + ∑ j ∈ J, w j * F (s j * h))) ≤ U

/-- Forgetting the reserved low paths gives the ordinary mixture bound. -/
theorem ReserveStage.forget {X : Type*} {c : X → ℕ} {F : ℝ → ℝ} {U b M : ℝ}
    (stage : ReserveStage c F U b M) (hb : 0 < b) : RoundedStage c F U b M := by
  intro h hh
  obtain ⟨T, a, R, hR, ha, hcut, L, z, W, hW, hcard, hz, hstep⟩ := stage h hh
  refine ⟨T, a, R, hR, ha, hcut, L, z, W, hW, hcard, hz, ?_⟩
  intro u J w s hu hu1 hw hm hbudget
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / b) hu
  exact le_trans (add_le_add le_rfl (le_add_of_nonneg_left (by positivity)))
    (hstep u J w s hu hu1 hw hm hbudget)

/-- Taking every low path and using no additional scales recovers
the rounded cut comparison from the full mixture inequality. -/
private theorem RoundedStage.unweighted {X : Type*} {c : X → ℕ} {F : ℝ → ℝ}
    {U b : ℝ} {M : ℝ} (stage : RoundedStage c F U b M) (hb : 1 < b) (hbM : b ≤ M)
    (h : ℝ) (hh : 0 < h) :
    ∃ (T : Finset X) (a : X → ℕ) (R : ℕ),
      R = ∑ e ∈ T, a e ∧
      (∀ e, h / b ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e) ∧
      (∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ)) ∧
      h * (R : ℝ) ≤ (b / M) * U + (1 - b / M) * F h := by
  obtain ⟨T, a, R, hR, ha, hcut, L, z, W, hW, hcard, hz, hstage⟩ := stage h hh
  refine ⟨T, a, R, hR, ha, hcut, ?_⟩
  have hb0 : 0 < b := by linarith
  have hM : (0 : ℝ) < M := by linarith
  have h1 := hstage 1 ∅ 0 0 ((div_le_one hb0).mpr hb.le) le_rfl (by simp)
    (by simp) (by intro t ht ht'; linarith)
  have hfil : L.filter (fun i => z i ≤ 1) = L := filter_true_of_mem fun i hi => (hz i hi).2
  rw [hfil, sum_empty, sub_zero, one_mul, sum_empty, add_zero] at h1
  have hzsum : (L.card : ℝ) * (1 / b) ≤ ∑ i ∈ L, z i := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := L) (fun i hi => (hz i hi).1)
  have h2 : h * L.card ≤ (b / M) * (U - W) := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzsum hh.le) hM.le
    have h4 := h3.trans (le_sub_iff_add_le.mpr h1)
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]
    field_simp at h4
    linarith only [h4]
  rw [← hcard]
  linarith only [h2, mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr ((div_le_one hM).mpr hbM))]

/-- Every scale admits a cut simultaneously bounding all rounded flows
and controlling the price of adding the low-capacity band. -/
private theorem stage_lemma_recursive
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (M : ℝ) (b : ℝ) (hb : 1 < b)
    (ih : ∀ m < n, ∀ {f' : V → Finset V → ℕ}, IntegralRankFlow f' m →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ z, rankPathEdge (g z) i A) = f' i A) ∧
        maxFlowValLin (capAllLin ok f') ≤ M * ((∑ z, hitScoreLin E (g z) : ℕ) : ℝ))
    (U : ℕ) (hU_eq : U = maxFlowValLin (capAllLin ok f))
    (hJ_lt : ∀ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g →
      (∀ i A, (∑ z, rankPathEdge (g z) i A) = f i A) → M * ((∑ z, hitScoreLin E (g z) : ℕ) : ℝ) < U)
    : ReserveStage (capAllLin ok f) (roundedProfile (capAllLin ok f)) U b M := by
  intro h hh_pos
  let x := h / b
  have hb0 : 0 < b := by linarith
  have hx : 0 < x := div_pos hh_pos hb0
  let cap' (e : V × Finset V) : ℕ :=
    if ok e.1 e.2 ∧ e.1 ∈ e.2 ∧ Nat.ceil x ≤ f e.1 e.2 then
      max 1 (Nat.floor ((f e.1 e.2 : ℝ) / h))
    else 0
  have hcap'_zero (i : V) (A : Finset V) (hi : i ∉ A) : cap' (i, A) = 0 := by
    simp [cap', hi]
  have hne : (∅ : Finset V) ≠ univ := univ_nonempty.ne_empty.symm
  obtain ⟨m, S, hmle, hmbal, hsS, htS, hcut⟩ :=
    exists_integral_max_flow_with_cut.{u, u} gapBottomLin Prod.snd cap' ∅ univ hne
      (fun e he => hcap'_zero e.1 e.2 (by rw [show e.2 = ∅ from he]; simp))
  let R : ℕ := ∑ e with gapBottomLin e = ∅, m e
  have hR_cut : R = ∑ e with gapBottomLin e ∈ S ∧ e.2 ∉ S, cap' e := hcut
  have mflow : IntegralRankFlow (fun i A => m (i, A)) R :=
    rebuild_gap_lin m
      (fun i A hi => Nat.eq_zero_of_le_zero ((hmle (i, A)).trans_eq (hcap'_zero i A hi))) hmbal
  obtain ⟨a, ha⟩ := integralRankFlow_decomposition _ _ mflow

  let T := (univ : Finset (V × Finset V)).filter (fun e => gapBottomLin e ∈ S ∧ e.2 ∉ S)
  refine ⟨T, cap', R, hR_cut, ?_, ?_, ?_⟩
  · intro e he
    change x ≤ (capAllLin ok f e : ℝ) at he
    unfold capAllLin at he ⊢
    split_ifs at he ⊢ with cond
    · simp only [cap', cond.1, cond.2, Nat.ceil_le.mpr he, and_self, ite_true, le_refl]
    · simp only [Nat.cast_zero] at he
      exact (not_le.mpr hx he).elim
  · intro y hy
    unfold roundedProfile
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (maxFlowValLin_le_cut (rounded_zero (capAllLin_zero ok f) y) hsS htS)) hy.le
  -- Split the `R` unit paths into `Low` and `High`
  let Low := univ.filter (fun y : Fin R => ∃ i, (f i (rankLowerSet (a y) i) : ℝ) < h)
  let High := univ.filter (fun y : Fin R => ¬ ∃ i, (f i (rankLowerSet (a y) i) : ℝ) < h)
  have hdisj : Disjoint Low High := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Low ∪ High = univ := by
    ext y
    simp only [Low, High, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em _
  have hcard : Low.card + High.card = R := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have a_cond (y : Fin R) (i : V) :
      ok i (rankLowerSet (a y) i) ∧ i ∈ rankLowerSet (a y) i ∧
        Nat.ceil x ≤ f i (rankLowerSet (a y) i) := by
    have hb : (∑ z : Fin R, rankPathEdge (a z) i (rankLowerSet (a y) i)) ≤
        cap' (i, rankLowerSet (a y) i) := by
      rw [ha]; exact hmle _
    rw [← sum_erase_add univ _ (mem_univ y)] at hb
    simp only [rankPathEdge, ite_true, cap'] at hb
    split_ifs at hb with cond
    · exact cond
    · omega
  have ahit (y : Fin R) : a y ∈ E := (test _).mpr fun i => (a_cond y i).1
  have awide (y : Fin R) (i : V) : Nat.ceil x ≤ f i (rankLowerSet (a y) i) := (a_cond y i).2.2
  -- High paths witness the rounded flow value at scale h.
  let wH (i : V) (A : Finset V) : ℕ := ∑ y ∈ High, rankPathEdge (a y) i A
  have wHflow : IntegralRankFlow wH High.card := sample_flow_gap_lin High a
  have hhigh (e : V × Finset V) : wH e.1 e.2 ≤ ⌊(capAllLin ok f e : ℝ) / h⌋₊ := by
    by_cases hz : wH e.1 e.2 = 0
    · simp [hz]
    obtain ⟨y, hy, hne_y⟩ := exists_ne_zero_of_sum_ne_zero hz
    have heq : rankLowerSet (a y) e.1 = e.2 := by
      by_contra hne_e
      exact hne_y (by simp [rankPathEdge, hne_e])
    have hnotlow := (mem_filter.mp hy).2
    push Not at hnotlow
    have hhi : h ≤ (f e.1 e.2 : ℝ) := heq ▸ hnotlow e.1
    have hcond := heq ▸ a_cond y e.1
    have hwH_le_cap' : wH e.1 e.2 ≤ cap' e := by
      calc
        wH e.1 e.2 ≤ ∑ z : Fin R, rankPathEdge (a z) e.1 e.2 :=
          sum_le_sum_of_subset (subset_univ High)
        _ = m e := ha e.1 e.2
        _ ≤ cap' e := hmle e
    have hfl_ge1 : 1 ≤ Nat.floor ((f e.1 e.2 : ℝ) / h) :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div hh_pos]; exact hhi)
    refine hwH_le_cap'.trans ?_
    simp only [cap', capAllLin, hcond.1, hcond.2.1, hcond.2.2, and_self, ite_true,
      max_eq_right hfl_ge1, le_refl]
  have hhigh_le : h * (High.card : ℝ) ≤ roundedProfile (capAllLin ok f) h := by
    unfold roundedProfile
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_maxFlowValLin_of_rankFlow
      (rounded_zero (capAllLin_zero ok f) h) wHflow hhigh)) hh_pos.le
  let d (y : Fin R) : ℕ := univ.inf' univ_nonempty (fun i => f i (rankLowerSet (a y) i))
  have hdatt (y : Fin R) : ∃ i, f i (rankLowerSet (a y) i) ≤ d y := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => f i (rankLowerSet (a y) i))
    exact ⟨i, hi.symm.le⟩
  have hdle (y : Fin R) (i : V) : d y ≤ f i (rankLowerSet (a y) i) :=
    inf'_le _ (mem_univ i)
  have hdwide (y : Fin R) : x ≤ (d y : ℝ) := by
    obtain ⟨i, hi⟩ := hdatt y
    exact Nat.ceil_le.mp ((awide y i).trans hi)
  let z (y : Fin R) : ℝ := d y / h
  refine ⟨Low, z, h * High.card, hhigh_le, ?_, ?_, ?_⟩
  · rw [← mul_add, add_comm (High.card : ℝ), ← Nat.cast_add, hcard]
  · intro y hy
    refine ⟨(le_div_iff₀ hh_pos).mpr ?_, (div_le_one hh_pos).mpr ?_⟩
    · rw [one_div, inv_mul_eq_div]
      exact hdwide y
    · obtain ⟨i, hi⟩ := (mem_filter.mp hy).2
      exact (Nat.cast_le.mpr (hdle y i)).trans hi.le
  intro u J w s hu _ hw hws hbudget
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / b) hu
  let P := Low.filter fun y => z y ≤ u
  let Q := Low.filter fun y => ¬ z y ≤ u
  have hun : P ∪ Q = Low := filter_union_filter_not_eq _ _
  have hdis : Disjoint P Q := disjoint_filter.mpr fun _ _ h h' => h' h
  have hsum : h * (∑ y ∈ P, z y) = ((∑ y ∈ P, d y : ℕ) : ℝ) := by
    rw [mul_sum, Nat.cast_sum]
    exact sum_congr rfl fun y _ => mul_div_cancel₀ _ hh_pos.ne'
  rw [show h * (∑ i ∈ Low with z i ≤ u, z i) = _ from hsum]
  refine charge_mixture flow M ih U hU_eq hJ_lt a d ahit P ?_
    (fun y _ => hdatt y) wHflow (sample_flow_gap_lin Q a) (u * h) (by positivity) h hh_pos J w s
    (fun j hj => ⟨(hw j hj).1, hu0.trans (hw j hj).2⟩) (by linarith) ?_
  · intro y _
    exact Nat.cast_pos.mp (hx.trans_le (hdwide y))
  intro e
  have hvalid (y : Fin R) :
      d y * rankPathEdge (a y) e.1 e.2 ≤ capAllLin ok f e * rankPathEdge (a y) e.1 e.2 := by
    by_cases heq : rankLowerSet (a y) e.1 = e.2
    · have cond := heq ▸ a_cond y e.1
      have hle : d y ≤ f e.1 e.2 := heq ▸ hdle y e.1
      simp only [rankPathEdge, heq, ite_true, capAllLin, cond.1, cond.2.1, and_self, mul_one]
      exact hle
    · simp [rankPathEdge, heq]
  rw [← add_assoc]
  refine mixture_edge h u hh_pos hu0 J w s hw hws hbudget (capAllLin ok f e)
    (wH e.1 e.2) (∑ y ∈ Low, rankPathEdge (a y) e.1 e.2) _ (hhigh e) ?_ ?_ ?_
  · have hsum_le : wH e.1 e.2 + (∑ y ∈ Low, rankPathEdge (a y) e.1 e.2) ≤ cap' e := by
      unfold wH
      rw [← sum_union hdisj.symm]
      exact (sum_le_sum_of_subset (subset_univ _)).trans
        ((ha e.1 e.2).le.trans (hmle e))
    refine hsum_le.trans ?_
    dsimp only [cap', capAllLin]
    split_ifs with ho hc
    · exact le_rfl
    · exact (hc ⟨ho.1, ho.2.1⟩).elim
    all_goals exact Nat.zero_le _
  · rw [← hun, sum_union hdis, Nat.cast_add, mul_add]
    refine add_le_add ?_ ?_
    · rw [← Nat.cast_mul, Nat.cast_le, mul_sum]
      exact sum_le_sum fun y _ => hvalid y
    · rw [Nat.cast_sum, mul_sum, mul_sum]
      refine sum_le_sum fun y hy => ?_
      have hwid : u * h ≤ (d y : ℝ) :=
        ((lt_div_iff₀ hh_pos).mp (lt_of_not_ge (mem_filter.mp hy).2)).le
      have hdv : (d y : ℝ) * rankPathEdge (a y) e.1 e.2 ≤
          (capAllLin ok f e : ℝ) * rankPathEdge (a y) e.1 e.2 := by exact_mod_cast hvalid y
      exact (mul_le_mul_of_nonneg_right hwid (Nat.cast_nonneg _)).trans hdv
  · rw [← hun, sum_union hdis, Nat.cast_add, mul_add]
    refine add_le_add ?_ le_rfl
    rw [Nat.cast_sum, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hh_pos).mp (mem_filter.mp hy).2)
      (Nat.cast_nonneg _)

/-- Rule out a profile consistent with losing all but a fraction `1/M`.
The exact reciprocal scales are useful for dyadic cut comparisons. -/
def NoRoundedProfile (X : Type*) (b : ℝ) (M : ℝ) : Prop :=
  ∀ (c : X → ℕ) (F : ℝ → ℝ) (U : ℝ), 0 < U →
    (∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U) →
    (∀ y : ℝ, U < y → F y = 0) →
    (∀ n : ℕ, 0 < n → F (1 / (n : ℝ)) = U) →
    RoundedStage c F U b M → False

/-- A rounded profile obstruction that includes the unused low paths. -/
def NoReserveProfile (X : Type*) (b : ℝ) (M : ℝ) : Prop :=
  ∀ (c : X → ℕ) (F : ℝ → ℝ) (U : ℝ), 0 < U →
    (∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U) →
    (∀ y : ℝ, U < y → F y = 0) →
    (∀ n : ℕ, 0 < n → F (1 / (n : ℝ)) = U) →
    ReserveStage c F U b M → False

private theorem noRoundedProfile_dyadic (X : Type*) : NoRoundedProfile X 8 274 := by
  intro c F U hU _ hvan hexact hstage
  have h0 : F 1 = U := by simpa using hexact 1 (by norm_num)
  apply dyadicDeficitImpossible (fun k => F (2 ^ k)) U hU (by simpa using h0)
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt U (by norm_num : (1 : ℝ) < 2)
    exact ⟨N, fun k hk => hvan _ (hN.trans_le (pow_le_pow_right₀ (by norm_num) hk))⟩
  intro k hk N
  obtain ⟨T, a, R, hR, ha, hcut, hr⟩ :=
    hstage.unweighted (by norm_num) (by norm_num) (2 ^ k) (by positivity)
  have hs := greedyRankDyadicCut T c a R (2 ^ k) (by positivity) N F hR ha hcut
  have hback : F (2 ^ k / 8) = F (2 ^ (k - 3)) := by
    by_cases hk3 : 3 ≤ k
    · apply congrArg F
      rw [div_eq_iff (by norm_num : (8 : ℝ) ≠ 0), show (8 : ℝ) = 2 ^ 3 by norm_num,
        ← pow_add, Nat.sub_add_cancel hk3]
    · have h2 := hexact 2 (by norm_num)
      have h4 := hexact 4 (by norm_num)
      interval_cases k <;> norm_num [h0] at h2 h4 ⊢ <;> assumption
  rw [hback] at hs
  simp only [← pow_add, one_div, ← div_eq_inv_mul] at hs
  refine hs.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  norm_num at hr ⊢
  exact hr

private theorem noRoundedProfile_egyptian (X : Type*) : NoRoundedProfile X 6 121 := by
  intro c F U hU hbnd hvan _ hstage
  exact greedyRankRealImpossible c F U hU hbnd hvan
    (by simpa using hstage.unweighted (by norm_num) (by norm_num))

private theorem noRoundedProfile_weighted (X : Type*) : NoRoundedProfile X 8 108 := by
  intro c F U hU hbnd hvan _ hstage
  exact greedyRankWeightedImpossible c F U hU hbnd hvan
    (by simpa only [RoundedStage, Nat.cast_ofNat] using hstage)

private theorem take_linear_retention (M : ℝ) (hM : 0 ≤ M) (b : ℝ) (hb : 1 < b)
    (impossible : NoReserveProfile (V × Finset V) b M)
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i)) :
    ∀ (n : ℕ) {f : V → Finset V → ℕ}, IntegralRankFlow f n →
      ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
        (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧
        maxFlowValLin (capAllLin ok f) ≤ M * ((∑ x, hitScoreLin E (g x) : ℕ) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f flow
    by_contra! fails
    obtain ⟨g, hg, edges, _⟩ := flow.greedy_prefer 1
    have hU := lt_of_le_of_lt (mul_nonneg hM (Nat.cast_nonneg _)) (fails g hg edges)
    have hc := capAllLin_zero ok f
    exact impossible _ (roundedProfile (capAllLin ok f)) _ hU
      (rounded_bounds hc) (rounded_vanish hc) (rounded_exact hc)
      (stage_lemma_recursive test flow M b hb ih _ rfl fails)

/-- Excluding a rounded deficit profile gives a real-factor guarantee for
every event tested by edge conditions on the ranking path. -/
theorem retain_credit (M : ℝ) (hM : 0 ≤ M) (b : ℝ) (hb : 1 < b)
    (impossible : NoReserveProfile (V × Finset V) b M)
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k : ℕ} (kw : (K : ℝ) * eventMass w E = k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧
      (k : ℝ) ≤ M * (j : ℝ) := by
  obtain ⟨seed, rfl, agree⟩ := fit
  obtain ⟨f, flow, loads⟩ := exists_integralRankFlow p hp K grid
  have edges := (rankEdgeMass_eq_iff (pushMass seed (uniformVec (Fin K))) p).mpr
    (fun S i => congrFun (congrFun agree S) i)
  have counts (i : V) (A : Finset V) : (∑ x, rankPathEdge (seed x) i A) = f i A := by
    have h := uniform_rank_seed_edge_counts hK seed i A
    rw [edges, loads] at h
    exact_mod_cast h.symm
  have hits : (∑ x, hitScoreLin E (seed x)) = k := by
    rw [uniform_rank_seed_counts hK seed E] at kw
    exact Nat.cast_injective (R := ℝ) kw
  have hk_le_U : k ≤ maxFlowValLin (capAllLin ok f) := by
    let T := univ.filter (fun x => seed x ∈ E)
    have hTcard : T.card = k := by
      rw [← hits]
      simp only [T, card_filter, hitScoreLin]
    let ws (i : V) (A : Finset V) : ℕ := ∑ x ∈ T, rankPathEdge (seed x) i A
    have wsflow : IntegralRankFlow ws T.card := sample_flow_gap_lin T seed
    rw [← hTcard]
    refine le_maxFlowValLin_of_rankFlow (capAllLin_zero ok f) wsflow fun e => ?_
    by_cases hz : ws e.1 e.2 = 0
    · simp [hz]
    have hpos : 0 < ws e.1 e.2 := Nat.pos_of_ne_zero hz
    obtain ⟨x, hx, hne_x⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    have heq : rankLowerSet (seed x) e.1 = e.2 := by
      by_contra ne
      exact hne_x (by simp [rankPathEdge, ne])
    have hok : ok e.1 e.2 := heq ▸ (test _).mp (mem_filter.mp hx).2 e.1
    have hin : e.1 ∈ e.2 := by
      by_contra hi
      have := wsflow.zero_of_notMem e.1 e.2 hi
      omega
    have hle_f : ws e.1 e.2 ≤ f e.1 e.2 := by
      rw [← counts]; exact sum_le_sum_of_subset (subset_univ T)
    simp only [capAllLin, hok, hin, and_self, ite_true]
    exact hle_f
  obtain ⟨a, ha, ea, score⟩ := take_linear_retention M hM b hb impossible test K flow
  refine ⟨∑ x, hitScoreLin E (a x), _, ⟨a, ha, rfl, rankSeed_fits_of_counts hK loads a ea⟩,
    uniform_rank_seed_counts hK a E, (Nat.cast_le.mpr hk_le_U).trans score⟩

/-- Excluding a rounded deficit profile gives a real-factor guarantee for
every event tested by edge conditions on the ranking path. -/
theorem retain_ratio (M : ℝ) (hM : 0 ≤ M) (b : ℝ) (hb : 1 < b)
    (impossible : NoRoundedProfile (V × Finset V) b M)
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k : ℕ} (kw : (K : ℝ) * eventMass w E = k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧
      (k : ℝ) ≤ M * (j : ℝ) := by
  refine retain_credit M hM b hb ?_ test hp hK grid fit kw
  intro c F U hU hbnd hvan hex stage
  exact impossible c F U hU hbnd hvan hex (stage.forget (by linarith))

private theorem retain_at (M : ℕ) (b : ℝ) (hb : 1 < b)
    (impossible : NoRoundedProfile (V × Finset V) b M)
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k : ℕ} (kw : (K : ℝ) * eventMass w E = k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧
      k ≤ M * j := by
  obtain ⟨j, g, hg, eq, he⟩ := retain_ratio M (Nat.cast_nonneg _) b hb impossible test hp hK grid fit kw
  exact ⟨j, g, hg, eq, by exact_mod_cast he⟩

/-- A real-factor profile obstruction controls the count of simultaneous
winners, with the optimum taken over all laws having the given menu table. -/
theorem simultaneous_credit (M : ℝ) (hM : 0 ≤ M) (b : ℝ) (hb : 1 < b)
    (impossible : NoReserveProfile (V × Finset V) b M) : GreedyRankRetentionRatio V M := by
  intro p hp K hK grid req E
  obtain ⟨_, _, w, fit, best⟩ := rankMenuConjunctionBounds p hp K hK grid req
  have test (r : Equiv.Perm V) :
      r ∈ E ↔ ∀ i, RankPrefix.permitted req i (rankLowerSet r i) := by
    simpa only [RankPrefix.clean, mem_univ, forall_true_left] using
      (RankPrefix.permitted_iff r req).symm
  obtain ⟨k, _, _, _, kw, _, leK, _⟩ := RankPrefix.retain_five_hits test hp hK grid fit
  obtain ⟨j, g, hg, jg, hlin⟩ := retain_credit M hM b hb impossible test hp hK grid fit kw
  have upper (u : Equiv.Perm V → ℝ) (hu : IsProbVec u) (agree : rankMenuMass u = rankMenuMass p) :
      eventMass u E ≤ eventMass w E := (best u hu agree).2
  have eg := greedyRankFits_subset p K hg
  have hj : j ≤ k := by
    have he := upper g (empiricalRankFits_prob hK eg) eg.choose_spec.2
    have h := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K)
    rw [kw, jg] at h
    exact_mod_cast h
  exact ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, hlin⟩

/-- A real-factor profile obstruction controls the count of simultaneous
winners, with the optimum taken over all laws having the given menu table. -/
theorem simultaneous_ratio (M : ℝ) (hM : 0 ≤ M) (b : ℝ) (hb : 1 < b)
    (impossible : NoRoundedProfile (V × Finset V) b M) : GreedyRankRetentionRatio V M := by
  refine simultaneous_credit M hM b hb ?_
  intro c F U hU hbnd hvan hex stage
  exact impossible c F U hU hbnd hvan hex (stage.forget (by linarith))

private theorem simultaneous_at (M : ℕ) (b : ℝ) (hb : 1 < b)
    (impossible : NoRoundedProfile (V × Finset V) b M) : GreedyRankRetentionAt V M := by
  simpa only [GreedyRankRetentionRatio, GreedyRankRetentionAt, ← Nat.cast_mul, Nat.cast_le]
    using simultaneous_ratio M (Nat.cast_nonneg _) b hb impossible

/-- For any edge-tested event on a `1/K` menu grid, an empirical fit with `k`
hits admits an ordered (greedy) fit retaining `j` hits with `k ≤ 108 * j`. -/
theorem retain_weighted (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k : ℕ} (kw : (K : ℝ) * eventMass w E = k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧
      k ≤ 108 * j := by
  exact retain_at 108 8 (by norm_num) (noRoundedProfile_weighted _) test hp hK grid fit kw

/-- For any edge-tested event on a `1/K` menu grid, an empirical fit with `k`
hits admits an ordered (greedy) fit retaining `j` hits with `k ≤ 121 * j`. -/
theorem retain_egyptian (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k : ℕ} (kw : (K : ℝ) * eventMass w E = k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧
      k ≤ 121 * j := by
  exact retain_at 121 6 (by norm_num) (noRoundedProfile_egyptian _) test hp hK grid fit kw

/-- For any edge-tested event on a `1/K` menu grid, an empirical fit with `k`
hits admits an ordered (greedy) fit retaining `j` hits with `k ≤ 482 * j`. -/
theorem retain_linear_retention (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k : ℕ} (kw : (K : ℝ) * eventMass w E = k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧
      k ≤ 482 * j := by
  obtain ⟨j, g, hg, jg, hlin⟩ := retain_egyptian test hp hK grid fit kw
  exact ⟨j, g, hg, jg, by omega⟩

end RankPrefix

variable [Nonempty V]

/-- Comparing rounded flows at powers of two gives a universal factor of 274. -/
theorem greedyRankDyadicRetention : GreedyRankDyadicRetention V :=
  RankPrefix.simultaneous_at 274 8 (by norm_num) (RankPrefix.noRoundedProfile_dyadic _)

/-- Comparing rounded flows at positive real scales retains at least one
hit per 121 simultaneous successes, rounding up. -/
theorem greedyRankEgyptianRetention : GreedyRankEgyptianRetention V :=
  RankPrefix.simultaneous_at 121 6 (by norm_num) (RankPrefix.noRoundedProfile_egyptian _)

/-- Choosing which low paths to exhaust retains at least one hit per 108
simultaneous successes, rounding the retained count up. -/
theorem greedyRankWeightedRetention : GreedyRankWeightedRetention V :=
  RankPrefix.simultaneous_at 108 8 (by norm_num) (RankPrefix.noRoundedProfile_weighted _)

/-- Universal constant competitive ratio theorem: for simultaneous winner
conjunctions on a `1/K` menu grid, an ordered (greedy) decomposition retains
`j` hits satisfying `k ≤ 482 * j` (i.e., `j ≥ ⌈k / 482⌉ = Ω(k)`). -/
theorem greedyRankLinearRetention : GreedyRankLinearRetention V := by
  intro p hp K hK grid req E
  obtain ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, hlin⟩ :=
    greedyRankEgyptianRetention p hp K hK grid req
  exact ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, by omega⟩

/-- Ceiling corollary of `greedyRankLinearRetention`: `⌈k / 482⌉ ≤ j` for all `k`. -/
theorem greedyRankLinearRetention_ceil
    (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (K : ℕ) (hK : 0 < K) (grid : RankMenuGrid p K)
    (req : Set (RankMenu V × V)) :
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ Nat.ceil ((k : ℝ) / 482) ≤ j := by
  obtain ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, hlin⟩ :=
    greedyRankLinearRetention p hp K hK grid req
  refine ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, ?_⟩
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 482)]
  have hlin_r : (k : ℝ) ≤ 482 * (j : ℝ) := by exact_mod_cast hlin
  linarith

/-- Ceiling corollary of `greedyRankEgyptianRetention`: `⌈k / 121⌉ ≤ j` for all `k`. -/
theorem greedyRankEgyptianRetention_ceil
    (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (K : ℕ) (hK : 0 < K) (grid : RankMenuGrid p K)
    (req : Set (RankMenu V × V)) :
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ Nat.ceil ((k : ℝ) / 121) ≤ j := by
  obtain ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, hlin⟩ :=
    greedyRankEgyptianRetention p hp K hK grid req
  refine ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, ?_⟩
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 121)]
  have hlin_r : (k : ℝ) ≤ 121 * (j : ℝ) := by exact_mod_cast hlin
  linarith

/-- Ceiling corollary of `greedyRankWeightedRetention`: `⌈k / 108⌉ ≤ j` for all `k`. -/
theorem greedyRankWeightedRetention_ceil
    (p : Equiv.Perm V → ℝ) (hp : IsProbVec p) (K : ℕ) (hK : 0 < K) (grid : RankMenuGrid p K)
    (req : Set (RankMenu V × V)) :
    let E := simultaneousRankWinners req
    ∃ k j : ℕ, ∃ w ∈ empiricalRankFits p K, ∃ g ∈ greedyRankFits p K,
      (K : ℝ) * eventMass w E = k ∧
      (∀ u, IsProbVec u → rankMenuMass u = rankMenuMass p → eventMass u E ≤ eventMass w E) ∧
      (K : ℝ) * eventMass g E = j ∧
      j ≤ k ∧ k ≤ K ∧ Nat.ceil ((k : ℝ) / 108) ≤ j := by
  obtain ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, hlin⟩ :=
    greedyRankWeightedRetention p hp K hK grid req
  refine ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, ?_⟩
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 108)]
  have hlin_r : (k : ℝ) ≤ 108 * (j : ℝ) := by exact_mod_cast hlin
  linarith

end RankingsWithoutFrequencies.Foundations.Choice
