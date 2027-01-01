module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankConjunctionPackingStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankConjunctionLoss
import Mathlib.Tactic

@[expose] public section

/-! # Packing successful paths with controlled overlap

To secure L ≥ 2 hits from a successful flow of value J, reduce every
positive capacity below L to one. Dividing the flow by L − 1 fits the
reduced capacities. If J > ⌊(L − 1)/2⌋ (L − 1), integrality therefore
provides at least ⌈L/2⌉ paths whose shared edges have load at least L.
After peeling unit edges each packed path has room for at least two
copies unless at most one more hit is needed.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Combinatorics
open scoped Classical

universe u
variable {V : Type u} [Fintype V] [LinearOrder V]

namespace RankPrefix

private def bottom (e : V × Finset V) := e.2.erase e.1

private theorem sum_from (w : V → Finset V → ℕ)
    (zero : ∀ i A, i ∉ A → w i A = 0) (A : Finset V) :
    (∑ e with bottom e = A, w e.1 e.2) = rankFlowOutgoing w A := by
  rw [sum_filter, Fintype.sum_prod_type, rankFlowOutgoing, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [bottom]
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

private theorem sum_into (w : V → Finset V → ℕ) (A : Finset V) :
    (∑ e : V × Finset V with e.2 = A, w e.1 e.2) = ∑ i, w i A := by
  simp [sum_filter, Fintype.sum_prod_type]

private theorem rebuild (m : V × Finset V → ℕ)
    (zero : ∀ i A, i ∉ A → m (i,A) = 0)
    (bal : ∀ A, A ≠ ∅ → A ≠ univ →
      (∑ e with bottom e = A, m e) = ∑ e with e.2 = A, m e) :
    IntegralRankFlow (fun i A => m (i,A)) (∑ e with bottom e = ∅, m e) := by
  let outgoing (A : Finset V) := ∑ e with bottom e = A, m e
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
  rw [← sum_into (fun i A => m (i,A)) A, ← sum_from (fun i A => m (i,A)) zero]
  change incoming A + (if A = ∅ then outgoing ∅ else 0) =
    outgoing A + (if A = univ then outgoing ∅ else 0)
  by_cases h : A = univ
  · subst A
    have total : (∑ B, (incoming B + (if B = ∅ then outgoing ∅ else 0))) =
        (∑ B, outgoing B) + outgoing ∅ := by
      have hi : (∑ B, incoming B) = ∑ e, m e :=
        sum_fiberwise_of_maps_to (g := Prod.snd) (fun _ _ => mem_univ _) m
      have ho : (∑ B, outgoing B) = ∑ e, m e :=
        sum_fiberwise_of_maps_to (g := bottom) (fun _ _ => mem_univ _) m
      rw [sum_add_distrib, hi, ho]
      simp
    rw [← sum_erase_add univ _ (mem_univ univ), ← sum_erase_add univ outgoing (mem_univ univ)] at total
    have other : (∑ B ∈ univ.erase (univ : Finset V),
        (incoming B + (if B = ∅ then outgoing ∅ else 0))) =
        ∑ B ∈ univ.erase (univ : Finset V), outgoing B :=
      sum_congr rfl fun B hB => internal B (mem_erase.mp hB).1
    rw [other, add_assoc] at total
    rw [ite_eq_left rfl]
    exact Nat.add_left_cancel total
  rw [ite_eq_right h, add_zero]
  exact internal A h

private def truncate (J c : ℕ) : ℕ := if c = 0 then 0 else if c < J then 1 else c

variable [Nonempty V]

private theorem rounded {w : V → Finset V → ℕ} {J : ℕ}
    (flow : IntegralRankFlow w J) (L : ℕ) (hL : 2 ≤ L)
    (many : (L - 1) / 2 * (L - 1) < J) :
    ∃ (p : ℕ) (a : Fin p → Equiv.Perm V), L ≤ 2 * p ∧
      (∀ x i, 0 < w i (rankLowerSet (a x) i)) ∧
      ∀ x y, x ≠ y → ∀ i, rankLowerSet (a x) i = rankLowerSet (a y) i →
        L ≤ w i (rankLowerSet (a y) i) := by
  let cap (e : V × Finset V) := truncate L (w e.1 e.2)
  have zero (i : V) (A : Finset V) (hi : i ∉ A) : cap (i,A) = 0 := by
    simp [cap, truncate, flow.zero_of_notMem i A hi]
  have ne : (∅ : Finset V) ≠ univ := univ_nonempty.ne_empty.symm
  obtain ⟨m, bound, bal, best⟩ :=
    exists_integral_max_flow.{u,u} bottom Prod.snd cap ∅ univ ne (by
      intro e he
      exact zero e.1 e.2 (by rw [show e.2 = ∅ from he]; simp))
  have flow' := rebuild m
    (fun i A hi => Nat.eq_zero_of_le_zero ((bound (i,A)).trans_eq (zero i A hi))) bal
  let d := (L : ℝ) - 1
  have hd : 1 ≤ d := by
    unfold d
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have pos : 0 < d := by linarith
  have fits (e : V × Finset V) : (w e.1 e.2 : ℝ) / d ≤ cap e := by
    simp only [cap, truncate]
    split
    · rename_i h
      simp [h]
    split
    · rename_i h
      rw [Nat.cast_one, div_le_iff₀ pos, one_mul]
      have : (w e.1 e.2 : ℝ) + 1 ≤ L := by exact_mod_cast h
      unfold d
      linarith
    exact div_le_self (by positivity) hd
  have val := best (fun e => (w e.1 e.2 : ℝ) / d) (fun _ => by positivity) fits (by
    intro A hs ht
    have eq := flow.balance A
    rw [ite_eq_right hs, ite_eq_right ht, add_zero, add_zero] at eq
    rw [← sum_div, ← sum_div, ← Nat.cast_sum, ← Nat.cast_sum, sum_into,
      sum_from w flow.zero_of_notMem, eq])
  have src := flow.balance ∅
  have no_in : (∑ i, w i ∅) = 0 :=
    sum_eq_zero fun i _ => flow.zero_of_notMem i _ (notMem_empty i)
  rw [no_in, ite_eq_left rfl, ite_eq_right ne, zero_add, add_zero] at src
  rw [← sum_div, ← Nat.cast_sum, sum_from w flow.zero_of_notMem, ← src] at val
  have high : (L - 1) / 2 < ∑ e with bottom e = ∅, m e := by
    have h : (((L - 1) / 2 : ℕ) : ℝ) < (J : ℝ) / d := by
      rw [lt_div_iff₀ pos]
      have hm : (↑((L - 1) / 2 * (L - 1) : ℕ) : ℝ) < J := by exact_mod_cast many
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hm
      exact hm
    have h' := h.trans_le val
    exact_mod_cast h'
  obtain ⟨a, ha⟩ := integralRankFlow_decomposition _ _ flow'
  have uses (z : Fin (∑ e with bottom e = ∅, m e)) (i : V) :
      0 < w i (rankLowerSet (a z) i) := by
    have h := bound (i,rankLowerSet (a z) i)
    change m (i,rankLowerSet (a z) i) ≤ truncate L (w i (rankLowerSet (a z) i)) at h
    rw [← ha, ← sum_erase_add univ _ (mem_univ z)] at h
    by_contra! hz
    have hz' : w i (rankLowerSet (a z) i) = 0 := by omega
    simp [rankPathEdge, truncate, hz'] at h
  refine ⟨_, a, by omega, uses, ?_⟩
  intro x y xy i eq
  have h := bound (i,rankLowerSet (a y) i)
  change m (i,rankLowerSet (a y) i) ≤ truncate L (w i (rankLowerSet (a y) i)) at h
  rw [← ha, ← sum_erase_add univ _ (mem_univ y),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨xy, mem_univ _⟩)] at h
  by_contra! low
  simp [rankPathEdge, eq, truncate, low, (uses y i).ne'] at h

variable {n K : ℕ} {f : V → Finset V → ℕ} {E : Set (Equiv.Perm V)}

omit [Nonempty V] in
private theorem sample_flow (T : Finset (Fin K)) (s : Fin K → Equiv.Perm V) :
    IntegralRankFlow (fun i A => ∑ x ∈ T, rankPathEdge (s x) i A) T.card := by
  constructor
  · intro i A hi
    exact sum_eq_zero fun x _ => (rankPathEdge_integralFlow (s x)).zero_of_notMem i A hi
  intro A
  have eq := sum_congr (s₁ := T) rfl (fun x _ => (rankPathEdge_integralFlow (s x)).balance A)
  simp only [sum_add_distrib] at eq
  rw [sum_comm, rankFlowOutgoing, sum_comm (s := univ.filter (· ∉ A))]
  simpa only [rankFlowOutgoing, sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero] using eq

private noncomputable def point (E : Set (Equiv.Perm V)) (r : Equiv.Perm V) : ℕ :=
  if r ∈ E then 1 else 0

/-- Exhaust the active ranking before moving to the unused members of a
packing. Each unused path has room for two hits or all remaining hits,
whichever is smaller. An edge common to two paths has room for all of them. -/
private theorem take_packing {p : ℕ} (a : Fin p → Equiv.Perm V)
    (hs : ∀ x, a x ∈ E) (flow : IntegralRankFlow f n)
    (r : Equiv.Perm V) (hr : r ∈ E) (S : Finset (Fin p))
    (L : ℕ) (available : 0 < L → ∀ i, 0 < f i (rankLowerSet r i))
    (left : ∀ i, L ≤ f i (rankLowerSet r i) + 2 * S.card)
    (right : ∀ y ∈ S, ∀ i, min 2 L ≤ f i (rankLowerSet (a y) i))
    (shared : ∀ y ∈ S, ∀ i, rankLowerSet r i = rankLowerSet (a y) i →
      L ≤ f i (rankLowerSet (a y) i))
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i, rankLowerSet (a x) i = rankLowerSet (a y) i →
      L ≤ f i (rankLowerSet (a y) i)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧
      ((∀ i, 0 < f i (rankLowerSet r i)) → ∃ x, x.val = 0 ∧ g x = r) ∧
      L ≤ ∑ x, point E (g x) := by
  induction n generalizing f r S L with
  | zero =>
    have hz : L = 0 := by
      by_contra! ne
      obtain ⟨i⟩ := ‹Nonempty V›
      have h := available (Nat.pos_of_ne_zero ne) i
      rw [rank_flow_value_zero f flow _ _] at h
      omega
    obtain ⟨g, gr, edges, pref⟩ := flow.greedy_prefer r
    exact ⟨g, gr, edges, pref, by omega⟩
  | succ n ih =>
    by_cases hz : L = 0
    · obtain ⟨g, gr, edges, pref⟩ := flow.greedy_prefer r
      exact ⟨g, gr, edges, pref, by omega⟩
    obtain ⟨rest, rf, split⟩ := flow.take_path r (available (Nat.pos_of_ne_zero hz))
    have carry (i : V) (A : Finset V) (c : ℕ) (h : c ≤ f i A) : c - 1 ≤ rest i A := by
      have hh := split i A
      unfold rankPathEdge at hh
      split at hh <;> omega
    have first (i : V) : L - 1 ≤ rest i (rankLowerSet r i) + 2 * S.card := by
      have h := split i (rankLowerSet r i)
      simp only [rankPathEdge, ite_true] at h
      have := left i
      omega
    have second (y : Fin p) (hy : y ∈ S) (i : V) :
        min 2 (L - 1) ≤ rest i (rankLowerSet (a y) i) := by
      by_cases eq : rankLowerSet r i = rankLowerSet (a y) i
      · exact (min_le_right ..).trans (carry _ _ _ (shared y hy i eq))
      have h := split i (rankLowerSet (a y) i)
      rw [show rankPathEdge r i _ = 0 from ite_eq_right eq] at h
      have := right y hy i
      omega
    have next : ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
        (∀ i A, (∑ x, rankPathEdge (g x) i A) = rest i A) ∧
        ((∀ i, 0 < rest i (rankLowerSet r i)) → ∃ x, x.val = 0 ∧ g x = r) ∧
        L - 1 ≤ ∑ x, point E (g x) := by
      by_cases done : L - 1 = 0
      · obtain ⟨g, gr, edges, pref⟩ := rf.greedy_prefer r
        exact ⟨g, gr, edges, pref, by omega⟩
      by_cases repeatable : ∀ i, 0 < rest i (rankLowerSet r i)
      · exact ih rf r hr S (L - 1) (fun _ => repeatable) first second
          (fun y hy i eq => carry _ _ _ (shared y hy i eq))
          (fun x hx y hy ne i eq => carry _ _ _ (pair x hx y hy ne i eq))
      have stop := repeatable
      push Not at stop
      obtain ⟨i, hi⟩ := stop
      have budget : L - 1 ≤ 2 * S.card := by have := first i; omega
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
      have newleft (b : V) :
          L - 1 ≤ rest b (rankLowerSet (a x) b) + 2 * (S.erase x).card := by
        have := second x hx b
        rw [card_erase_of_mem hx]
        omega
      obtain ⟨g, gr, edges, _, hits⟩ := ih rf (a x) (hs x) (S.erase x) (L - 1)
        (fun _ b => by have := second x hx b; omega) newleft
        (fun y hy => second y (mem_erase.mp hy).2)
        (fun y hy b eq =>
          carry _ _ _ (pair x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm b eq))
        (fun y hy z hz ne b eq =>
          carry _ _ _ (pair y (mem_erase.mp hy).2 z (mem_erase.mp hz).2 ne b eq))
      exact ⟨g, gr, edges, fun h => (repeatable h).elim, hits⟩
    obtain ⟨g, hg, edges, pref, hits⟩ := next
    refine ⟨Fin.cons r g, .cons _ hg ?_, ?_, (fun _ => ⟨0, rfl, by simp⟩), ?_⟩
    · simpa only [edges] using pref
    · intro i A
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, edges]
      rw [add_comm, split]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, show point E r = 1 by simp [point, hr]]
    omega

variable {s : Fin K → Equiv.Perm V} {S : Finset (Fin K)} {ok : V → Finset V → Prop}

private theorem pack_wide
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (counts : ∀ i A, (∑ x ∈ S, rankPathEdge (s x) i A) = f i A)
    (wide : ∀ x ∈ S, ∀ i, 2 ≤ f i (rankLowerSet (s x) i))
    (L : ℕ) (goal : L ≤ ∑ x ∈ S, point E (s x)) (rich : 2 ≤ L → (L - 1) / 2 * (L - 1) < ∑ x ∈ S, point E (s x)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ L ≤ ∑ x, point E (g x) := by
  by_cases hz : L = 0
  · obtain ⟨g, hg, edges, _⟩ := flow.greedy_prefer 1
    exact ⟨g, hg, edges, by omega⟩
  let T := S.filter (fun x => s x ∈ E)
  have many : L ≤ T.card := by
    simpa only [point, T, card_filter] using goal
  by_cases small : L < 2
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨xs, hit⟩ := mem_filter.mp hx
    have w := wide x xs
    obtain ⟨g, hg, edges, pref⟩ := flow.greedy_prefer (s x)
    obtain ⟨z, _, eq⟩ := pref (fun i => lt_of_lt_of_le (by decide) (w i))
    refine ⟨g, hg, edges, ?_⟩
    rw [← sum_erase_add univ _ (mem_univ z), eq, show point E (s x) = 1 by simp [point, hit]]
    omega
  let w (i : V) (A : Finset V) := ∑ x ∈ T, rankPathEdge (s x) i A
  have hL : 2 ≤ L := by omega
  obtain ⟨p, a, size, uses, common⟩ :=
    rounded (sample_flow T s) L hL (by simpa only [point, T, card_filter] using rich hL)
  have good (z : Equiv.Perm V) (h : ∀ i, 0 < w i (rankLowerSet z i)) :
      z ∈ E ∧ ∀ i, 2 ≤ f i (rankLowerSet z i) := by
    have both (i : V) : ok i (rankLowerSet z i) ∧ 2 ≤ f i (rankLowerSet z i) := by
      obtain ⟨x, hx, use⟩ := exists_ne_zero_of_sum_ne_zero (h i).ne'
      obtain ⟨xs, hit⟩ := mem_filter.mp hx
      have he : rankLowerSet (s x) i = rankLowerSet z i := by
        by_contra ne
        exact use (by simp [rankPathEdge, ne])
      rw [← he]
      exact ⟨(test _).mp hit i, wide x xs i⟩
    exact ⟨(test _).mpr fun i => (both i).1, fun i => (both i).2⟩
  let x : Fin p := ⟨0, by omega⟩
  have good' (z : Fin p) := good (a z) (uses z)
  have both (y z : Fin p) (ne : y ≠ z) (i : V)
      (eq : rankLowerSet (a y) i = rankLowerSet (a z) i) :
      L ≤ f i (rankLowerSet (a z) i) := by
    rw [← counts]
    exact (common y z ne i eq).trans (sum_le_sum_of_subset (filter_subset _ _))
  obtain ⟨g, hg, edges, _, enough⟩ := take_packing a (fun z => (good' z).1) flow
    (a x) (good' x).1 (univ.erase x) L
    (fun _ i => lt_of_lt_of_le (by decide) ((good' x).2 i))
    (fun i => by
      rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
      have := (good' x).2 i
      omega)
    (fun y _ i => (min_le_left ..).trans ((good' y).2 i))
    (fun y hy => both x y (mem_erase.mp hy).1.symm)
    (fun y _ z _ => both y z)
  exact ⟨g, hg, edges, enough⟩

private theorem lower_target {L k h : ℕ} (one : h ≤ 1)
    (rich : 2 ≤ L → (L - 1) / 2 * (L - 1) < k)
    (le : 2 ≤ L - h) : (L - h - 1) / 2 * (L - h - 1) < k - h := by
  by_cases zero : h = 0
  · subst h
    simpa using rich (by omega)
  have better : (L - h - 1) / 2 * (L - h - 1) < (L - 1) / 2 * (L - 1) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : (L - h - 1) / 2 ≤ (L - 1) / 2))
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have := rich (by omega)
  omega

private theorem pack_target
    (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    (flow : IntegralRankFlow f n)
    (size : S.card = n)
    (counts : ∀ i A, (∑ x ∈ S, rankPathEdge (s x) i A) = f i A)
    (L : ℕ) (goal : L ≤ ∑ x ∈ S, point E (s x)) (rich : 2 ≤ L → (L - 1) / 2 * (L - 1) < ∑ x ∈ S, point E (s x)) :
    ∃ g : Fin n → Equiv.Perm V, IsGreedyRankSeed n g ∧
      (∀ i A, (∑ x, rankPathEdge (g x) i A) = f i A) ∧ L ≤ ∑ x, point E (g x) := by
  induction n generalizing f S L with
  | zero =>
    have hS := card_eq_zero.mp size
    subst S
    exact ⟨Fin.elim0, .nil, by simpa using counts, by simpa using goal⟩
  | succ n ih =>
    by_cases wide : ∀ x ∈ S, ∀ i, 2 ≤ f i (rankLowerSet (s x) i)
    · exact pack_wide test flow counts wide L goal rich
    push Not at wide
    obtain ⟨x, hx, i, small⟩ := wide
    have positive (a : V) : 0 < f a (rankLowerSet (s x) a) := by
      rw [← counts, ← sum_erase_add S _ hx]
      simp [rankPathEdge]
    obtain ⟨rest, rf, split⟩ := flow.take_path (s x) positive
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
    rw [← sum_erase_add S _ hx] at rich
    have one : point E (s x) ≤ 1 := by unfold point; split <;> omega
    have next := lower_target one rich
    rw [Nat.add_sub_cancel] at next
    obtain ⟨g, hg, edges, enough⟩ :=
      ih rf newSize newCounts (L - point E (s x)) (by omega) next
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

/-- An empirical witness with k successes gives an ordered fit with at least
L successes if L ≤ k and ⌊(L − 1)/2⌋(L − 1) < k. The event may impose any
edge restrictions. -/
theorem retain_packed_hits (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K)
    {k L : ℕ} (kw : (K : ℝ) * eventMass w E = k)
    (goal : L ≤ k) (rich : 2 ≤ L → (L - 1) / 2 * (L - 1) < k) :
    ∃ j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass g E = j ∧ L ≤ j := by
  obtain ⟨s, rfl, agree⟩ := fit
  obtain ⟨f, flow, loads⟩ := exists_integralRankFlow p hp K grid
  have edges := (rankEdgeMass_eq_iff (pushMass s (uniformVec (Fin K))) p).mpr
    (fun S i => congrFun (congrFun agree S) i)
  have counts (i : V) (A : Finset V) : (∑ x, rankPathEdge (s x) i A) = f i A := by
    have h := uniform_rank_seed_edge_counts hK s i A
    rw [edges, loads] at h
    exact_mod_cast h.symm
  have hits : (∑ x, point E (s x)) = k := by
    rw [uniform_rank_seed_counts hK s E] at kw
    exact Nat.cast_injective (R := ℝ) kw
  obtain ⟨a, ha, ea, score⟩ :=
    pack_target test flow (by simp : (univ : Finset (Fin K)).card = K) counts L
      (goal.trans_eq hits.symm) (by rw [hits]; exact rich)
  exact ⟨∑ x, point E (a x), _, ⟨a, ha, rfl, rankSeed_fits_of_counts hK loads a ea⟩,
    uniform_rank_seed_counts hK a E, score⟩

private theorem scale_target (k : ℕ) :
    ∃ L : ℕ, L ≤ k ∧ (2 ≤ L → (L - 1) / 2 * (L - 1) < k) ∧
      min 4 k ≤ L ∧ Nat.sqrt (2 * k) ≤ L ∧
      ∀ t : ℕ, t ≤ k → (2 ≤ t → (t - 1) / 2 * (t - 1) < k) → t ≤ L := by
  let T := (range (k + 1)).filter (fun t => 2 ≤ t → (t - 1) / 2 * (t - 1) < k)
  have ne : T.Nonempty := ⟨0, by simp [T]⟩
  have top := mem_filter.mp (max'_mem T ne)
  have best (t : ℕ) (ht : t ≤ k) (rich : 2 ≤ t → (t - 1) / 2 * (t - 1) < k) :
      t ≤ T.max' ne :=
    le_max' T t (mem_filter.mpr ⟨mem_range.mpr (by omega), rich⟩)
  refine ⟨T.max' ne, Nat.le_of_lt_succ (mem_range.mp top.1), top.2, ?_, ?_, best⟩
  · have few (L : ℕ) (h : L ≤ k) (low : 2 ≤ L) (high : L ≤ 4) :
        (L - 1) / 2 * (L - 1) < k := by
      interval_cases L <;> omega
    exact best _ (min_le_right 4 k) (fun low => few _ (min_le_right ..) low (min_le_left ..))
  let t := Nat.sqrt (2 * k)
  have sq : t * t ≤ 2 * k := Nat.sqrt_le _
  have le : t ≤ k := by
    by_contra! h
    have step : k + 1 ≤ t := by omega
    nlinarith [Nat.mul_le_mul step step]
  refine best t le ?_
  intro pos
  have small : (t - 1) * (t - 1) < t * t := Nat.mul_self_lt_mul_self (by omega)
  have twice : 2 * ((t - 1) / 2) ≤ t - 1 := by omega
  nlinarith [Nat.mul_le_mul_right (t - 1) twice]

/-- A single ordered fit reaches every target certified by the packing
threshold. It preserves all hits if there are at most two failures. -/
theorem retain_scaled_hits (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K) :
    ∃ k j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass w E = k ∧
      (K : ℝ) * eventMass g E = j ∧ k ≤ K ∧
      min 4 k ≤ j ∧ (K ≤ k + 2 → k ≤ j) ∧ k - j ≤ K - 7 ∧ Nat.sqrt (2 * k) ≤ j ∧
      ∀ t : ℕ, t ≤ k → (2 ≤ t → (t - 1) / 2 * (t - 1) < k) → t ≤ j := by
  obtain ⟨k, j, g, hg, kw, jg, leK, _, enough, _⟩ := retain_hits test hp hK grid fit
  obtain ⟨L, goal, rich, four, root, best⟩ := scale_target k
  by_cases close : K ≤ k + 2
  · refine ⟨k, j, g, hg, kw, jg, leK, by omega, enough, by omega, by omega, ?_⟩
    exact fun _ h _ => h.trans (enough close)
  obtain ⟨b, a, ha, ea, score⟩ := retain_packed_hits test hp hK grid fit kw goal rich
  exact ⟨k, b, a, ha, kw, ea, leK, four.trans score, by omega, by omega, root.trans score,
    fun t h h' => (best t h h').trans score⟩

/-- For any event that tests the edges of one ranking, an ordered fit retains
four hits from an empirical fit if available, and preserves or improves the
number of hits whenever there are at most two failures. -/
theorem retain_four_hits (test : ∀ r, r ∈ E ↔ ∀ i, ok i (rankLowerSet r i))
    {p w : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    (hK : 0 < K) (grid : RankMenuGrid p K) (fit : w ∈ empiricalRankFits p K) :
    ∃ k j : ℕ, ∃ g ∈ greedyRankFits p K, (K : ℝ) * eventMass w E = k ∧
      (K : ℝ) * eventMass g E = j ∧ k ≤ K ∧
        min 4 k ≤ j ∧ (K ≤ k + 2 → k ≤ j) ∧ k - j ≤ K - 7 := by
  obtain ⟨k, j, g, hg, kw, jg, leK, lo, enough, diff, _⟩ :=
    retain_scaled_hits test hp hK grid fit
  exact ⟨k, j, g, hg, kw, jg, leK, lo, enough, diff⟩

end RankPrefix

variable [Nonempty V]

/-- One ordered decomposition attains all certified hit targets at once for
a conjunction with unrestricted maximum k/K. -/
theorem greedyRankConjunctionScale : GreedyRankConjunctionScale V := by
  intro p hp K hK grid req E
  obtain ⟨_, _, w, fit, best⟩ := rankMenuConjunctionBounds p hp K hK grid req
  have test (r : Equiv.Perm V) :
      r ∈ E ↔ ∀ i, RankPrefix.permitted req i (rankLowerSet r i) := by
    simpa only [RankPrefix.clean, mem_univ, forall_true_left] using
      (RankPrefix.permitted_iff r req).symm
  obtain ⟨k, j, g, hg, kw, jg, leK, low, enough, diff, root, all⟩ :=
    RankPrefix.retain_scaled_hits test hp hK grid fit
  have upper (u : Equiv.Perm V → ℝ) (hu : IsProbVec u) (agree : rankMenuMass u = rankMenuMass p) :
      eventMass u E ≤ eventMass w E := (best u hu agree).2
  have eg := greedyRankFits_subset p K hg
  have hj : j ≤ k := by
    have he := upper g (empiricalRankFits_prob hK eg) eg.choose_spec.2
    have h := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K)
    rw [kw, jg] at h
    exact_mod_cast h
  exact ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, low, by omega, diff, root, all⟩

/-- A conjunction of winners with either at most four hits or at most two
misses at the unrestricted maximum admits an ordered maximizer. -/
theorem greedyRankConjunctionPacking : GreedyRankConjunctionPacking V := by
  intro p hp K hK grid req
  obtain ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, low, near, diff, _⟩ :=
    greedyRankConjunctionScale p hp K hK grid req
  exact ⟨k, j, w, fit, g, hg, kw, upper, jg, hj, leK, low, near, diff⟩

end RankingsWithoutFrequencies.Foundations.Choice
