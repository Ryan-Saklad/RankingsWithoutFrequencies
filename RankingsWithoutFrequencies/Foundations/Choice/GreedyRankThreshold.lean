module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankThresholdStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankConjunctionPacking
public import RankingsWithoutFrequencies.Foundations.Choice.RankFiveRoute
import Mathlib.Tactic

@[expose] public section

/-! # A greedy reconstruction retaining five hits

Take unit-load paths first. When all used edges carry at least two units,
route packets of sizes 2,2,1 through five successful paths. The double
packets only share edges of load at least five. Exhaust the first packet's
path. If it carries exactly two units, the other three remain feasible.
If it carries at least three, the second double packet covers the shortfall.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

namespace RankPrefix

variable {n K : ℕ} {f : V → Finset V → ℕ} {E : Set (Equiv.Perm V)}
  {ok : V → Finset V → Prop}

private noncomputable def scoreFive (E : Set (Equiv.Perm V)) (r : Equiv.Perm V) : ℕ :=
  if r ∈ E then 1 else 0

variable [Nonempty V]

/-- Extend a selected family of successful paths to a full empirical fit. -/
private theorem complete_paths (flow : IntegralRankFlow f n)
    (s : Fin K → Equiv.Perm V) (good : ∀ x, s x ∈ E)
    (le : ∀ i A, (∑ x, rankPathEdge (s x) i A) ≤ f i A) :
    ∃ g : Fin n → Equiv.Perm V,
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ K ≤ ∑ x, scoreFive E (g x) := by
  induction K generalizing n f with
  | zero =>
    obtain ⟨g, eg⟩ := integralRankFlow_decomposition _ _ flow
    exact ⟨g, eg, Nat.zero_le _⟩
  | succ K ih =>
    have h (i : V) (A : Finset V) := le i A
    have step (i : V) (A : Finset V) : rankPathEdge (s 0) i A +
        (∑ x : Fin K, rankPathEdge (s x.succ) i A) ≤ f i A := by
      rw [← Fin.sum_univ_succ (fun x => rankPathEdge (s x) i A)]
      exact h i A
    have pos (i : V) : 0 < f i (rankLowerSet (s 0) i) := by
      have use := step i (rankLowerSet (s 0) i)
      rw [show rankPathEdge (s 0) i _ = 1 from ite_eq_left rfl] at use
      omega
    cases n with
    | zero =>
      obtain ⟨i⟩ := ‹Nonempty V›
      have := pos i
      rw [rank_flow_value_zero _ flow _ _] at this
      omega
    | succ n =>
      obtain ⟨rest, rf, split⟩ := flow.take_path (s 0) pos
      obtain ⟨g, edges, enough⟩ := ih rf (fun x => s x.succ) (fun x => good x.succ)
        (fun i A => by have := step i A; have := split i A; omega)
      refine ⟨Fin.cons (s 0) g, ?_, ?_⟩
      · intro i A
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, edges]
        rw [add_comm, split]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, show scoreFive E (s 0) = 1 by simp [scoreFive, good]]
      omega

/-- Retain up to four successes in a residual empirical decomposition. -/
private theorem residual_four
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (s : Fin n → Equiv.Perm V)
    (counts : ∀ i A, (∑ x, rankPathEdge (s x) i A) = f i A)
    (L : ℕ) (goal : L ≤ ∑ x, scoreFive E (s x)) (few : L ≤ 4) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ L ≤ ∑ x, scoreFive E (g x) := by
  by_cases hz : n = 0
  · subst n
    refine ⟨Fin.elim0, .nil, ?_, ?_⟩
    · simpa using counts
    simpa using goal
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  let _ : NeZero n := ⟨hz⟩
  let p := pushMass s (uniformVec (Fin n))
  have hp : IsProbVec p := isProbVec_pushMass s isProbVec_uniformVec
  have grid : RankMenuGrid p n :=
    (rankMenuMass_uniform_seed_iff p hp n hn).mp ⟨s, fun _ _ => rfl⟩
  have fit : p ∈ empiricalRankFits p n := ⟨s, rfl, rfl⟩
  obtain ⟨k, j, _, ⟨g, hg, rfl, agree⟩, kw, jg, _, low, _⟩ :=
    retain_four_hits test hp hn grid fit
  have edges := (rankEdgeMass_eq_iff _ p).mpr
    (fun S i => congrFun (congrFun agree S) i)
  refine ⟨g, hg, ?_, ?_⟩
  · intro i A
    have h := uniform_rank_seed_edge_counts hn g i A
    rw [edges, uniform_rank_seed_edge_counts hn s, counts] at h
    exact_mod_cast h.symm
  have a : (∑ x, scoreFive E (s x)) = k := by
    rw [uniform_rank_seed_counts hn s E] at kw
    exact Nat.cast_injective (R := ℝ) kw
  have b : (∑ x, scoreFive E (g x)) = j := by
    rw [uniform_rank_seed_counts hn g E] at jg
    exact Nat.cast_injective (R := ℝ) jg
  omega

/-- Exhaust the first ranking. It suffices to meet the residual target
if that ranking stops before the target has been reached. -/
private theorem exhaust_until (flow : IntegralRankFlow f n)
    (r : Equiv.Perm V) (hit : r ∈ E) (L : ℕ)
    (done : ∀ (d : ℕ), d < L → ∀ {m : ℕ} {h : V → Finset V → ℕ},
      IntegralRankFlow h m →
      (∀ i A, h i A + d * rankPathEdge r i A = f i A) →
      (∃ i, h i (rankLowerSet r i) = 0) →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ x, rankPathEdge (g x) i A) = h i A) ∧ L - d ≤ ∑ x, scoreFive E (g x)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧
      ((∀ i, 0 < f i (rankLowerSet r i)) → ∃ x, x.val = 0 ∧ g x = r) ∧
      L ≤ ∑ x, scoreFive E (g x) := by
  induction L generalizing n f with
  | zero =>
    obtain ⟨g, hg, edges, pref⟩ := flow.greedy_prefer r
    exact ⟨g, hg, edges, pref, Nat.zero_le _⟩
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
        obtain ⟨g, hg, edges, pref, enough⟩ := ih rf (by
          intro d hd m h hf sub stopped
          have remaining := done (d + 1) (by omega) hf (by
            intro i A
            rw [add_mul, one_mul, ← add_assoc, sub, split]) stopped
          simpa only [Nat.add_sub_add_right] using remaining)
        refine ⟨Fin.cons r g, .cons r hg ?_, ?_, fun _ => ⟨0, rfl, by simp⟩, ?_⟩
        · simpa only [edges] using pref
        · intro i A
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, edges]
          rw [add_comm, split]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, show scoreFive E r = 1 by simp [scoreFive, hit]]
        omega
    · have stopped : ∃ i, f i (rankLowerSet r i) = 0 := by
        push Not at active
        obtain ⟨i, hi⟩ := active
        exact ⟨i, by omega⟩
      obtain ⟨g, hg, edges, enough⟩ :=
        done 0 (by omega) flow (fun _ _ => by simp) stopped
      exact ⟨g, hg, edges, fun h => (active h).elim, by simpa using enough⟩

private theorem use_packets
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    {r t u : Equiv.Perm V} (hr : r ∈ E) (ht : t ∈ E) (hu : u ∈ E)
    (wide : ∀ i, 2 ≤ f i (rankLowerSet r i))
    (room : ∀ i A, 2 * rankPathEdge r i A + 2 * rankPathEdge t i A + rankPathEdge u i A ≤ f i A)
    (overlap : ∀ i, rankLowerSet r i = rankLowerSet t i → 5 ≤ f i (rankLowerSet t i)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ 5 ≤ ∑ x, scoreFive E (g x) := by
  suffices ∀ (d : ℕ), d < 5 → ∀ {m : ℕ} {h : V → Finset V → ℕ},
      IntegralRankFlow h m →
      (∀ i A, h i A + d * rankPathEdge r i A = f i A) →
      (∃ i, h i (rankLowerSet r i) = 0) →
      ∃ g : Fin m → Equiv.Perm V, IsGreedyRankSeed m g ∧
        (∀ i A, (∑ x, rankPathEdge (g x) i A) = h i A) ∧ 5 - d ≤ ∑ x, scoreFive E (g x) by
    obtain ⟨g, hg, edges, _, enough⟩ := exhaust_until flow r hr 5 this
    exact ⟨g, hg, edges, enough⟩
  intro d hd m h hf sub stopped
  obtain ⟨b, hb⟩ := stopped
  have two : 2 ≤ d := by
    have ends := sub b (rankLowerSet r b)
    rw [hb, show rankPathEdge r b _ = 1 from ite_eq_left rfl, mul_one] at ends
    have := wide b
    omega
  suffices ∃ (a : ℕ) (s : Fin a → Equiv.Perm V), 5 - d ≤ a ∧ (∀ x, s x ∈ E) ∧
      (∀ i A, (∑ x, rankPathEdge (s x) i A) ≤ h i A) by
    obtain ⟨a, s, enough, good, fits⟩ := this
    obtain ⟨g, eg, hits⟩ := complete_paths hf s good fits
    exact residual_four test g eg (5 - d) (enough.trans hits) (by omega)
  by_cases small : d = 2
  · subst d
    refine ⟨3, ![t,t,u], le_rfl, ?_, ?_⟩
    · intro x
      fin_cases x <;> simp [ht, hu]
    intro i A
    rw [Fin.sum_univ_three]
    change rankPathEdge t i A + rankPathEdge t i A + rankPathEdge u i A ≤ h i A
    have e := sub i A
    have bound := room i A
    omega
  refine ⟨5 - d, fun _ => t, le_rfl, fun _ => ht, ?_⟩
  intro i A
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have e := sub i A
  have bound := room i A
  by_cases atT : rankLowerSet t i = A
  · subst A
    have used : rankPathEdge t i (rankLowerSet t i) = 1 := ite_eq_left rfl
    rw [used, mul_one]
    by_cases eq : rankLowerSet r i = rankLowerSet t i
    · rw [show rankPathEdge r i _ = 1 from ite_eq_left eq, mul_one] at e
      have := overlap i eq
      omega
    rw [show rankPathEdge r i _ = 0 from ite_eq_right eq, mul_zero] at e
    omega
  rw [show rankPathEdge t i _ = 0 from ite_eq_right atT, mul_zero]
  omega

private theorem packed_five
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (s : Fin n → Equiv.Perm V)
    (counts : ∀ i A, (∑ x, rankPathEdge (s x) i A) = f i A)
    (goal : 5 ≤ ∑ x, scoreFive E (s x))
    (wide : ∀ x i, 2 ≤ f i (rankLowerSet (s x) i)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ 5 ≤ ∑ x, scoreFive E (g x) := by
  let hits := univ.filter (fun x => s x ∈ E)
  have many : 5 ≤ hits.card := by simpa only [hits, card_filter, scoreFive] using goal
  obtain ⟨T, _, sub, size⟩ :=
    exists_subsuperset_card_eq (empty_subset hits) (by simp : (∅ : Finset (Fin n)).card ≤ 5) many
  let e := (T.equivFinOfCardEq size).symm
  let a (x : Fin 5) := s (e x).val
  let w (i : V) (A : Finset V) := ∑ x, rankPathEdge (a x) i A
  have subflow (i : V) (A : Finset V) : w i A ≤ f i A := by
    unfold w a
    rw [Equiv.sum_comp e (fun z => rankPathEdge (s z.val) i A),
      sum_coe_sort T (fun z => rankPathEdge (s z) i A), ← counts]
    exact sum_le_sum_of_subset (subset_univ T)
  have supported (i : V) (A : Finset V) (pos : 0 < w i A) : ok i A ∧ 2 ≤ f i A := by
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    have eq : rankLowerSet (a x) i = A := by
      by_contra ne
      exact hx (by simp [rankPathEdge, ne])
    rw [← eq]
    exact ⟨(test _).mp (mem_filter.mp (sub (e x).property)).2 i, wide _ i⟩
  obtain ⟨r, t, u, budget⟩ := rankFiveRoute a
  let load (i : V) (A : Finset V) :=
    2 * rankPathEdge r i A + 2 * rankPathEdge t i A + rankPathEdge u i A
  have fit (i : V) (A : Finset V) :
      load i A ≤ f i A ∧ (0 < load i A → ok i A) ∧ (4 ≤ load i A → 5 ≤ f i A) := by
    have b : load i A ≤ (if w i A = 0 then 0 else if w i A = 5 then 5 else
        max 2 (min 3 (w i A))) := budget i A
    have le := subflow i A
    by_cases hz : w i A = 0
    · rw [ite_eq_left hz] at b
      exact ⟨by omega, by intro; omega, by omega⟩
    obtain ⟨pass, two⟩ := supported i A (Nat.pos_of_ne_zero hz)
    split_ifs at b <;> exact ⟨by omega, fun _ => pass, by omega⟩
  have good (z : Equiv.Perm V) (path : z = r ∨ z = t ∨ z = u) : z ∈ E := by
    refine (test _).mpr fun i => (fit i _).2.1 ?_
    rcases path with rfl | rfl | rfl <;> simp only [load] <;>
      rw [show rankPathEdge z i _ = 1 from ite_eq_left rfl] <;> omega
  refine use_packets test flow (r := r) (t := t) (u := u)
    (good _ (by simp)) (good _ (by simp)) (good _ (by simp)) ?_
    (fun i A => (fit i A).1) ?_
  · intro i
    apply le_trans _ (fit i _).1
    unfold load
    rw [show rankPathEdge r i _ = 1 from ite_eq_left rfl]
    omega
  intro i eq
  apply (fit i _).2.2
  unfold load
  rw [show rankPathEdge r i _ = 1 from ite_eq_left eq,
      show rankPathEdge t i _ = 1 from ite_eq_left rfl]
  omega

private theorem take_five
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (s : Fin n → Equiv.Perm V)
    (counts : ∀ i A, (∑ x, rankPathEdge (s x) i A) = f i A)
    (goal : 5 ≤ ∑ x, scoreFive E (s x)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ 5 ≤ ∑ x, scoreFive E (g x) := by
  induction n generalizing f with
  | zero => simp at goal
  | succ n ih =>
    by_cases wide : ∀ x i, 2 ≤ f i (rankLowerSet (s x) i)
    · exact packed_five test flow s counts goal wide
    push Not at wide
    obtain ⟨x, i, unit⟩ := wide
    have positive (b : V) : 0 < f b (rankLowerSet (s x) b) := by
      rw [← counts, x.sum_univ_succAbove]
      simp [rankPathEdge]
    obtain ⟨rest, rf, split⟩ := flow.take_path (s x) positive
    have depleted : rest i (rankLowerSet (s x) i) = 0 := by
      have h := split i (rankLowerSet (s x) i)
      simp only [rankPathEdge, ite_true] at h
      omega
    let tail (y : Fin n) := s (x.succAbove y)
    have tailCounts (b : V) (A : Finset V) :
        (∑ y, rankPathEdge (tail y) b A) = rest b A := by
      have eq := counts b A
      rw [x.sum_univ_succAbove] at eq
      have h := split b A
      unfold tail
      omega
    rw [x.sum_univ_succAbove] at goal
    have step : ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
        (∀ i A, (∑ y, rankPathEdge (g y) i A) = rest i A) ∧
        5 - scoreFive E (s x) ≤ ∑ y, scoreFive E (g y) := by
      by_cases hit : s x ∈ E
      · simp only [show scoreFive E (s x) = 1 by simp [scoreFive, hit]] at goal ⊢
        exact residual_four test tail tailCounts (5 - 1) (by unfold tail; omega) (by decide)
      simp only [show scoreFive E (s x) = 0 by simp [scoreFive, hit], zero_add, Nat.sub_zero] at goal ⊢
      exact ih rf tail tailCounts goal
    obtain ⟨g, hg, edges, enough⟩ := step
    refine ⟨Fin.cons (s x) g, .cons _ hg ?_, ?_, ?_⟩
    · intro all
      have h := all i
      rw [edges, depleted] at h
      omega
    · intro b A
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, edges]
      rw [add_comm, split]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

/-- For an event that tests edges, one ordered decomposition captures at
least five successes when available and meets the packing guarantees. -/
theorem retain_five_scaled (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K) :
    ∃ k j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass w E = k ∧
      (K : ℝ) * eventMass g E = j ∧ k ≤ K ∧
      min 5 k ≤ j ∧ (K ≤ k + 2 → k ≤ j) ∧ k - j ≤ K - 8 ∧ Nat.sqrt (2 * k) ≤ j ∧
      ∀ t : ℕ, t ≤ k → (2 ≤ t → (t - 1) / 2 * (t - 1) < k) → t ≤ j := by
  obtain ⟨k, j, g, hg, kw, jg, leK, low, near, _, root, all⟩ :=
    retain_scaled_hits test hp hK grid fit
  by_cases done : min 5 k ≤ j
  · exact ⟨k, j, g, hg, kw, jg, leK, done, near, by omega, root, all⟩
  obtain ⟨s, rfl, agree⟩ := fit
  obtain ⟨f, flow, loads⟩ := exists_integralRankFlow p hp K grid
  have edges := (rankEdgeMass_eq_iff (pushMass s (uniformVec (Fin K))) p).mpr
    (fun S i => congrFun (congrFun agree S) i)
  have counts (i : V) (A : Finset V) : (∑ x, rankPathEdge (s x) i A) = f i A := by
    have h := uniform_rank_seed_edge_counts hK s i A
    rw [edges, loads] at h
    exact_mod_cast h.symm
  have hits : (∑ x, scoreFive E (s x)) = k := by
    rw [uniform_rank_seed_counts hK s E] at kw
    exact Nat.cast_injective (R := ℝ) kw
  obtain ⟨a, ha, ea, score⟩ := take_five test flow s counts (by omega)
  have better : j ≤ ∑ x, scoreFive E (a x) := by omega
  exact ⟨k, ∑ x, scoreFive E (a x), _, ⟨a, ha, rfl, rankSeed_fits_of_counts hK loads a ea⟩,
    kw, uniform_rank_seed_counts hK a E, leK, by omega, fun h => (near h).trans better,
    by omega, root.trans better, fun t h h' => (all t h h').trans better⟩

/-- Any empirical fit admits an ordered fit retaining at least five hits if
available, or all hits if there were at most two failures. -/
theorem retain_five_hits (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K) :
    ∃ k j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass w E = k ∧
      (K : ℝ) * eventMass g E = j ∧ k ≤ K ∧
        min 5 k ≤ j ∧ (K ≤ k + 2 → k ≤ j) ∧ k - j ≤ K - 8 := by
  obtain ⟨k, j, g, hg, kw, jg, leK, lo, enough, diff, _⟩ :=
    retain_five_scaled test hp hK grid fit
  exact ⟨k, j, g, hg, kw, jg, leK, lo, enough, diff⟩

end RankPrefix

variable [Nonempty V]

/-- An ordered decomposition gives the exact conjunction upper endpoint for
every positive denominator up to eight, and loses at most one unit at nine. -/
theorem greedyRankThreshold : GreedyRankThreshold V := by
  intro p hp K hK grid req E
  obtain ⟨_, _, w, fit, best⟩ := rankMenuConjunctionBounds p hp K hK grid req
  have test (r : Equiv.Perm V) :
      r ∈ E ↔ ∀ i, RankPrefix.permitted req i (rankLowerSet r i) := by
    simpa only [RankPrefix.clean, mem_univ, forall_true_left] using
      (RankPrefix.permitted_iff r req).symm
  obtain ⟨k, j, g, hg, kw, jg, leK, low, enough, diff, root, all⟩ :=
    RankPrefix.retain_five_scaled test hp hK grid fit
  have upper (u : Equiv.Perm V → ℝ) (hu : IsProbVec u) (agree : rankMenuMass u = rankMenuMass p) :
      eventMass u E ≤ eventMass w E := (best u hu agree).2
  have eg := greedyRankFits_subset p K hg
  have hj : j ≤ k := by
    have he := upper g (empiricalRankFits_prob hK eg) eg.choose_spec.2
    have h := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K)
    rw [kw, jg] at h
    exact_mod_cast h
  refine ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, low, by omega, diff, ?_, ?_, root, all⟩
  · intro le
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hK : 0 < (K : ℝ)).ne'
    rw [kw, jg, show j = k by omega]
  · intro eq
    have one : (k : ℝ) ≤ j + 1 := by exact_mod_cast (show k ≤ j + 1 by omega)
    rw [eq, Nat.cast_ofNat] at kw jg
    linarith

end RankingsWithoutFrequencies.Foundations.Choice
