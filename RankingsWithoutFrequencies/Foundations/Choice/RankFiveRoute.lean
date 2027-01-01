module

public import RankingsWithoutFrequencies.Foundations.Choice.RankFiveCertificate
public import RankingsWithoutFrequencies.Foundations.Choice.RankFiveSplice
import Mathlib.Tactic

@[expose] public section

/-! # Routing weighted ranking paths

Process edges in order of increasing lower-set size. When several rankings
traverse the current edge, their prefixes can be permuted without changing
any later edge. Thus a sequence of packet assignments on the sets of users
can be implemented by full rankings. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

namespace RankFive

private def users (s : Fin 5 → Equiv.Perm V) (e : V × Finset V) : Finset (Fin 5) :=
  univ.filter fun x => rankPathEdge (s x) e.1 e.2 = 1

private theorem users_sum (s : Fin 5 → Equiv.Perm V) (e : V × Finset V) (a : Fin 5 → ℕ) :
    (∑ x ∈ users s e, a x) = ∑ x, a x * rankPathEdge (s x) e.1 e.2 := by
  rw [users, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases eq : rankLowerSet (s x) e.1 = e.2 <;> simp [rankPathEdge, eq]

private theorem permute (s : Fin 5 → Equiv.Perm V) (e : V × Finset V)
    (σ : Equiv.Perm (Fin 5)) (fix : ∀ i, i ∉ users s e → σ i = i) :
    ∃ u : Fin 5 → Equiv.Perm V, ∀ x (d : V × Finset V),
      (d.2.card ≤ e.2.card →
        rankPathEdge (u x) d.1 d.2 = rankPathEdge (s (σ x)) d.1 d.2) ∧
      (e.2.card ≤ d.2.card → rankPathEdge (u x) d.1 d.2 = rankPathEdge (s x) d.1 d.2) := by
  have same (x : Fin 5) (hx : x ∈ users s e) : rankLowerSet (s x) e.1 = e.2 := by
    by_contra ne
    simp [users, rankPathEdge, ne] at hx
  have step (x : Fin 5) : ∃ t : Equiv.Perm V, ∀ d : V × Finset V,
      (d.2.card ≤ e.2.card → rankPathEdge t d.1 d.2 = rankPathEdge (s (σ x)) d.1 d.2) ∧
      (e.2.card ≤ d.2.card → rankPathEdge t d.1 d.2 = rankPathEdge (s x) d.1 d.2) := by
    by_cases hx : x ∈ users s e
    · have hy : σ x ∈ users s e := by
        by_contra bad
        exact bad ((σ.injective (fix (σ x) bad)).symm ▸ hx)
      have eq := (same _ hy).trans (same _ hx).symm
      obtain ⟨t, ht⟩ := rankFiveSplice (s (σ x)) (s x) e.1 eq
      refine ⟨t, fun d => ?_⟩
      simpa only [same _ hy] using ht d.1 d.2
    · exact ⟨s x, fun d => ⟨fun _ => by rw [fix x hx], fun _ => rfl⟩⟩
  choose u hu using step
  exact ⟨u, hu⟩

private theorem route (s : Fin 5 → Equiv.Perm V) (a : Fin 5 → ℕ) (es : List (V × Finset V))
    (order : es.Pairwise fun e d => e.2.card ≤ d.2.card)
    (fits : FiveRoute a (es.map (users s))) :
    ∃ t : Fin 5 → Equiv.Perm V,
      (∀ d : V × Finset V, (∀ e ∈ es, d.2.card ≤ e.2.card) →
        ∀ x, rankPathEdge (t x) d.1 d.2 = rankPathEdge (s x) d.1 d.2) ∧
      ∀ d ∈ es, (∑ x, a x * rankPathEdge (t x) d.1 d.2) ≤ fiveBudget (users s d) := by
  induction es generalizing s a with
  | nil => exact ⟨s, fun _ _ _ => rfl, by simp⟩
  | cons e es ih =>
    rw [List.map_cons, FiveRoute] at fits
    obtain ⟨bound, σ, fix, next⟩ := fits
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp order
    obtain ⟨u, hu⟩ := permute s e σ fix
    have later (d) (hd : d ∈ es) : users u d = users s d := by
      ext x
      simp only [users, mem_filter, (hu x d).2 (first d hd)]
    have mapEq : es.map (users u) = es.map (users s) := List.map_congr_left later
    rw [← mapEq] at next
    obtain ⟨t, before, loads⟩ := ih u (a ∘ σ) tail next
    have earlier (d : V × Finset V) (hd : d.2.card ≤ e.2.card) (x : Fin 5) :
        rankPathEdge (t (σ.symm x)) d.1 d.2 = rankPathEdge (s x) d.1 d.2 := by
      rw [before d (fun b hb => hd.trans (first b hb)), (hu _ d).1 hd, σ.apply_symm_apply]
    refine ⟨t ∘ σ.symm, fun d hd => earlier d (hd e (by simp)), ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [users_sum] at bound
      simp only [Function.comp_apply, earlier d le_rfl]
      exact bound
    · have h := loads d hd
      rw [later d hd] at h
      rw [← Equiv.sum_comp σ]
      simpa only [Function.comp_apply, σ.symm_apply_apply] using h

end RankFive

open RankFive

/-- Five ranking paths can be routed as two double paths and a singleton,
using at most two units on edges carrying one or two input paths, at most
three on edges carrying three or four, and never using an absent edge. -/
theorem rankFiveRoute_of_certificate (cert : FiveRouteExists) (s : Fin 5 → Equiv.Perm V) :
    ∃ r t u : Equiv.Perm V, ∀ i A, let c := ∑ x, rankPathEdge (s x) i A
      2 * rankPathEdge r i A + 2 * rankPathEdge t i A + rankPathEdge u i A ≤
        (if c = 0 then 0 else if c = 5 then 5 else max 2 (min 3 c)) := by
  let es := (univ : Finset (V × Finset V)).toList.mergeSort
    (fun e d => decide (e.2.card ≤ d.2.card))
  have order : es.Pairwise fun e d => e.2.card ≤ d.2.card := by
    unfold es
    simpa using List.pairwise_mergeSort (le := fun e d => decide (e.2.card ≤ d.2.card))
      (fun a b c => by simpa using le_trans) (fun a b => by simpa using le_total _ _)
      (univ : Finset (V × Finset V)).toList
  obtain ⟨τ, fits⟩ := cert (es.map (users s))
  obtain ⟨t, _, loads⟩ := route s (fiveWeight ∘ τ) es order fits
  refine ⟨t (τ.symm 0), t (τ.symm 1), t (τ.symm 2), ?_⟩
  intro i A c
  have used : (users s (i,A)).card = c := by
    simpa [c] using users_sum s (i,A) (fun _ => 1)
  have h := loads (i,A) (by simp [es, List.mem_mergeSort])
  rw [← Equiv.sum_comp τ.symm, fiveBudget, used] at h
  simpa [Fin.sum_univ_succ, fiveWeight, add_assoc] using h

/-- Every five ranking paths carry a packing of two doubles and one single
that never sends four units on an edge used by fewer than five inputs.
Any shared edge of the two doubled paths has all five original users. -/
theorem rankFiveRoute (s : Fin 5 → Equiv.Perm V) :
    ∃ r t u : Equiv.Perm V, ∀ i A, let c := ∑ x, rankPathEdge (s x) i A
      2 * rankPathEdge r i A + 2 * rankPathEdge t i A + rankPathEdge u i A ≤
        (if c = 0 then 0 else if c = 5 then 5 else max 2 (min 3 c)) :=
  rankFiveRoute_of_certificate fiveRoute_exists s

end RankingsWithoutFrequencies.Foundations.Choice
