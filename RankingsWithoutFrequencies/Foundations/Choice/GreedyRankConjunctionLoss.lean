module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankConjunctionLossStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunction
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFlow
import Mathlib.Tactic

@[expose] public section

/-! # Ordered optima near the ends of the attainable range

Keep a finite set of respondents still to be processed. A path with an
edge of load one can be selected once and discarded. When no such path
remains, choosing any path forces two consecutive copies. A successful
path thus secures two hits. If at most two paths fail, every used forbidden
edge occurs in both, so duplicating either exhausts all forbidden edges.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

namespace RankPrefix

variable {K n : ℕ} {s : Fin K → Equiv.Perm V} {S : Finset (Fin K)}
    {f : V → Finset V → ℕ} {E : Set (Equiv.Perm V)} {ok : V → Finset V → Prop}

private noncomputable def hit (E : Set (Equiv.Perm V)) (r : Equiv.Perm V) : ℕ :=
  if r ∈ E then 1 else 0

private theorem positive_sample
    (counts : ∀ i A, (∑ x ∈ S, rankPathEdge (s x) i A) = f i A)
    {x : Fin K} (hx : x ∈ S) (i : V) : 0 < f i (rankLowerSet (s x) i) := by
  rw [← counts, ← sum_erase_add S _ hx]
  simp [rankPathEdge]

private theorem blocked_edge
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (i : V) (A : Finset V) (bad : ¬ok i A) :
    (∑ x ∈ S, rankPathEdge (s x) i A) + (∑ x ∈ S, hit E (s x)) ≤ S.card := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ S, 1 := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : s x ∈ E
      · have ne : rankLowerSet (s x) i ≠ A := fun eq => bad (eq ▸ (test _).mp hx i)
        simp [rankPathEdge, ne, hit, hx]
      · simp only [rankPathEdge, hit, ite_eq_right hx, add_zero]
        split <;> omega
    _ = _ := by simp

private theorem all_hits
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (g : Fin n → Equiv.Perm V)
    (zero : ∀ i A, ¬ok i A → (∑ x, rankPathEdge (g x) i A) = 0) :
    (∑ x, hit E (g x)) = n := by
  have good (x : Fin n) : g x ∈ E := by
    apply (test _).mpr
    intro i
    by_contra bad
    have h := zero i _ bad
    rw [← sum_erase_add univ _ (mem_univ x)] at h
    simp [rankPathEdge] at h
  simp [hit, good]

variable [Nonempty V]

private theorem two_copies (flow : IntegralRankFlow f (n + 1 + 1))
    (r : Equiv.Perm V) (twice : ∀ i, 2 ≤ f i (rankLowerSet r i)) :
    ∃ t : Fin n → Equiv.Perm V,
      IsGreedyRankSeed (n + 1 + 1) (Fin.cons r (Fin.cons r t)) ∧
      ∀ i A, (∑ x, rankPathEdge (t x) i A) + rankPathEdge r i A + rankPathEdge r i A =
        f i A := by
  obtain ⟨f₁, flow₁, split₁⟩ := flow.take_path r (fun i => lt_of_lt_of_le (by decide) (twice i))
  have pos (i : V) : 0 < f₁ i (rankLowerSet r i) := by
    have h := split₁ i (rankLowerSet r i)
    simp only [rankPathEdge, ite_true] at h
    have := twice i
    omega
  obtain ⟨f₂, flow₂, split₂⟩ := flow₁.take_path r pos
  obtain ⟨t, greedy, edges, prefer⟩ := flow₂.greedy_prefer r
  refine ⟨t, .cons r (.cons r greedy ?_) (fun _ => ⟨0, rfl, by simp⟩), ?_⟩
  · simpa only [edges] using prefer
  intro i A
  rw [edges, split₂, split₁]

private theorem double_start
    (size : S.card = n)
    (counts : ∀ i A, (∑ x ∈ S, rankPathEdge (s x) i A) = f i A)
    (wide : ∀ x ∈ S, ∀ i, 2 ≤ f i (rankLowerSet (s x) i))
    {x : Fin K} (hx : x ∈ S) :
    2 ≤ n := by
  obtain ⟨i⟩ := ‹Nonempty V›
  apply (wide x hx i).trans
  rw [← counts, ← size]
  calc
    _ ≤ ∑ _y ∈ S, 1 := sum_le_sum fun y _ => by unfold rankPathEdge; split <;> omega
    _ = _ := by simp

private theorem wide_case
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (size : S.card = n)
    (counts : ∀ i A, (∑ x ∈ S, rankPathEdge (s x) i A) = f i A)
    (wide : ∀ x ∈ S, ∀ i, 2 ≤ f i (rankLowerSet (s x) i))
    (L : ℕ) (goal : L ≤ ∑ x ∈ S, hit E (s x)) (near : L ≤ 2 ∨ n ≤ L + 2) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ L ≤ ∑ x, hit E (g x) := by
  by_cases empty : L = 0
  · obtain ⟨g, hg, edges, _⟩ := flow.greedy_prefer 1
    exact ⟨g, hg, edges, by omega⟩
  by_cases good : ∀ x ∈ S, s x ∈ E
  · obtain ⟨g, hg, edges, _⟩ := flow.greedy_prefer 1
    refine ⟨g, hg, edges, ?_⟩
    have full : (∑ x ∈ S, hit E (s x)) = n := by
      calc
        _ = ∑ _x ∈ S, 1 := sum_congr rfl fun x hx => by simp [hit, good x hx]
        _ = n := by simp [size]
    rw [all_hits test g]
    · exact goal.trans_eq full
    intro i A bad
    have bound := blocked_edge (s := s) (S := S) test i A bad
    rw [size, full, counts] at bound
    rw [edges]
    omega
  push Not at good
  obtain ⟨x, hx, miss⟩ := good
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (double_start size counts wide hx)
  by_cases small : L ≤ 2
  · obtain ⟨y, hy, yes⟩ : ∃ y ∈ S, s y ∈ E := by
      by_contra! none
      have zero : (∑ y ∈ S, hit E (s y)) = 0 :=
        sum_eq_zero fun y hy => by simp [hit, none y hy]
      omega
    obtain ⟨t, tg, te⟩ := two_copies flow (s y) (wide y hy)
    refine ⟨_, tg, ?_, ?_⟩
    · intro i A
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := te i A
      omega
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : hit E (s y) = 1 := by simp [hit, yes]
    omega
  obtain ⟨t, tg, te⟩ := two_copies flow (s x) (wide x hx)
  have clear (i : V) (A : Finset V) (bad : ¬ok i A) :
      (∑ y, rankPathEdge (t y) i A) = 0 := by
    have split := te i A
    by_cases uses : rankLowerSet (s x) i = A
    · have bound := blocked_edge (s := s) (S := S) test i A bad
      rw [size, counts] at bound
      simp only [rankPathEdge, ite_eq_left uses] at split
      have unit : rankPathEdge (s x) i A = 1 := by simp [rankPathEdge, uses]
      change (∑ y, rankPathEdge (t y) i A) + 1 + 1 = f i A at split
      omega
    have bound := blocked_edge (s := s) (S := S.erase x) test i A bad
    rw [card_erase_of_mem hx, size] at bound
    have rem := counts i A
    rw [← sum_erase_add S _ hx, show rankPathEdge (s x) i A = 0 by simp [rankPathEdge, uses],
      add_zero] at rem
    have restGoal := goal
    rw [← sum_erase_add S _ hx, show hit E (s x) = 0 by simp [hit, miss], add_zero] at restGoal
    have few : f i A < 2 := by omega
    have none (z : Fin K) (hz : z ∈ S) : rankPathEdge (s z) i A = 0 := by
      have neq : rankLowerSet (s z) i ≠ A := fun eq => by
        have ge := wide z hz i
        rw [eq] at ge
        omega
      simp [rankPathEdge, neq]
    have zero := (counts i A).symm.trans (sum_eq_zero none)
    omega
  refine ⟨_, tg, ?_, ?_⟩
  · intro i A
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have := te i A
    omega
  have restGoal := goal
  rw [← sum_erase_add S _ hx, show hit E (s x) = 0 by simp [hit, miss], add_zero] at restGoal
  obtain ⟨i, bad⟩ : ∃ i, ¬ok i (rankLowerSet (s x) i) := by
    rw [test] at miss
    push Not at miss
    exact miss
  have bound := blocked_edge (s := s) (S := S) test i _ bad
  rw [size, counts] at bound
  have := wide x hx i
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [all_hits test t clear]
  omega

private theorem retain
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (size : S.card = n)
    (counts : ∀ i A, (∑ x ∈ S, rankPathEdge (s x) i A) = f i A)
    (L : ℕ) (goal : L ≤ ∑ x ∈ S, hit E (s x)) (near : L ≤ 2 ∨ n ≤ L + 2) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ L ≤ ∑ x, hit E (g x) := by
  induction n generalizing f S L with
  | zero =>
    have hS := card_eq_zero.mp size
    subst S
    exact ⟨Fin.elim0, .nil, by simpa using counts, by simpa using goal⟩
  | succ n ih =>
    by_cases wide : ∀ x ∈ S, ∀ i, 2 ≤ f i (rankLowerSet (s x) i)
    · exact wide_case test flow size counts wide L goal near
    push Not at wide
    obtain ⟨x, hx, i, small⟩ := wide
    obtain ⟨rest, rf, split⟩ := flow.take_path (s x) (positive_sample counts hx)
    have depleted : rest i (rankLowerSet (s x) i) = 0 := by
      have h := split i (rankLowerSet (s x) i)
      simp only [rankPathEdge, ite_true] at h
      omega
    have newSize : (S.erase x).card = n := by rw [card_erase_of_mem hx, size]; omega
    have newCounts (a : V) (A : Finset V) : (∑ z ∈ S.erase x, rankPathEdge (s z) a A) =
        rest a A := by
      apply Nat.add_right_cancel (m := rankPathEdge (s x) a A)
      rw [sum_erase_add S _ hx, counts, split]
    rw [← sum_erase_add S _ hx] at goal
    have one : hit E (s x) ≤ 1 := by unfold hit; split <;> omega
    obtain ⟨g, hg, edges, enough⟩ :=
      ih rf newSize newCounts (L - hit E (s x)) (by omega) (by omega)
    refine ⟨Fin.cons (s x) g, .cons _ hg ?_, ?_, ?_⟩
    · intro all
      have h := all i
      rw [edges, depleted] at h
      omega
    · intro a A
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, edges]
      rw [add_comm, split]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

/-- Given any fit by K individuals, one ordered fit retains two successes if
available and retains all successes if at most two individuals fail an edge test.
The event of passing may be any intersection of edge requirements. -/
theorem retain_hits (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K) :
    ∃ k j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass w E = k ∧
      (K : ℝ) * eventMass g E = j ∧ k ≤ K ∧
        min 2 k ≤ j ∧ (K ≤ k + 2 → k ≤ j) ∧ k - j ≤ K - 5 := by
  obtain ⟨s, rfl, agree⟩ := fit
  obtain ⟨f, flow, loads⟩ := exists_integralRankFlow p hp K grid
  have edges := (rankEdgeMass_eq_iff (pushMass s (uniformVec (Fin K))) p).mpr
    (fun S i => congrFun (congrFun agree S) i)
  have counts (i : V) (A : Finset V) : (∑ x, rankPathEdge (s x) i A) = f i A := by
    have h := uniform_rank_seed_edge_counts hK s i A
    rw [edges, loads] at h
    exact_mod_cast h.symm
  let k := ∑ x, hit E (s x)
  have leK : k ≤ K := by
    calc
      _ ≤ ∑ _x : Fin K, 1 := sum_le_sum fun x _ => by unfold hit; split <;> omega
      _ = _ := by simp
  let L := if K ≤ k + 2 then k else min 2 k
  have hL : L ≤ k := by unfold L; split <;> omega
  have near : L ≤ 2 ∨ K ≤ L + 2 := by unfold L; split <;> omega
  obtain ⟨g, hg, gc, low⟩ :=
    retain test flow (by simp : (univ : Finset (Fin K)).card = K) counts L hL near
  refine ⟨k, ∑ x, hit E (g x), _, ⟨g, hg, rfl, rankSeed_fits_of_counts hK loads g gc⟩,
    uniform_rank_seed_counts hK s E, uniform_rank_seed_counts hK g E, leK, ?_⟩
  unfold L at low
  split at low <;> omega

end RankPrefix

variable [Nonempty V]

/-- Apply the retention guarantee to an empirical maximizer of the specified
conjunction over all laws reproducing the menu reports. -/
theorem greedyRankConjunctionLoss : GreedyRankConjunctionLoss V := by
  intro p hp K hK grid req E
  obtain ⟨_, _, w, fit, best⟩ := rankMenuConjunctionBounds p hp K hK grid req
  have test (r : Equiv.Perm V) :
      r ∈ E ↔ ∀ i, RankPrefix.permitted req i (rankLowerSet r i) := by
    simpa only [RankPrefix.clean, mem_univ, forall_true_left] using
      (RankPrefix.permitted_iff r req).symm
  obtain ⟨k, j, g, hg, kw, jg, leK, low, enough, diff⟩ :=
    RankPrefix.retain_hits test hp hK grid fit
  have upper (u : Equiv.Perm V → ℝ) (hu : IsProbVec u) (agree : rankMenuMass u = rankMenuMass p) :
      eventMass u E ≤ eventMass w E := (best u hu agree).2
  have eg := greedyRankFits_subset p K hg
  have hj : j ≤ k := by
    have he := upper g (empiricalRankFits_prob hK eg) eg.choose_spec.2
    have h := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K)
    rw [kw, jg] at h
    exact_mod_cast h
  exact ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, low, by omega, diff⟩

end RankingsWithoutFrequencies.Foundations.Choice
