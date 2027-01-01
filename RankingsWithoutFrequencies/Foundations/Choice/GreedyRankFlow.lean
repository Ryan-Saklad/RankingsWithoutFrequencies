module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFlowStatement
public import RankingsWithoutFrequencies.Foundations.Choice.UniformRankMenuSeed
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuAtomBounds
public import RankingsWithoutFrequencies.Foundations.Probability.CouplingSet
public import RankingsWithoutFrequencies.Foundations.Probability.TotalVariationTests
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

@[expose] public section

/-! # Prescribing the first path of an ordered decomposition

A positive integral flow can start with any supported path. The same path
is taken again while its edges still have positive residual load. Consecutive
copies encode the whole bottleneck step of an ordered path decomposition
in Caradonna and Turansick (2026), Appendix, Proposition 3.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- An empirical fit is a law on strict rankings. -/
theorem empiricalRankFits_prob {p q : Equiv.Perm V → ℝ} {K : ℕ} (hK : 0 < K)
    (hq : q ∈ empiricalRankFits p K) : IsProbVec q := by
  obtain ⟨seed, rfl, _⟩ := hq
  let _ : NeZero K := ⟨hK.ne'⟩
  exact isProbVec_pushMass seed isProbVec_uniformVec

/-- Every ordered fit is the distribution of K equally weighted observations. -/
theorem greedyRankFits_subset (p : Equiv.Perm V → ℝ) (K : ℕ) :
    greedyRankFits p K ⊆ empiricalRankFits p K := by
  rintro q ⟨seed, _, eq, agree⟩
  exact ⟨seed, eq, agree⟩

/-- The residual-path rule can honor any first choice with positive edge loads. -/
theorem IntegralRankFlow.greedy_prefer [Nonempty V] {K : ℕ}
    {f : V → Finset V → ℕ} (hf : IntegralRankFlow f K) (a : Equiv.Perm V) :
    ∃ seed : Fin K → Equiv.Perm V, IsGreedyRankSeed K seed ∧
      (∀ i A, (∑ k, rankPathEdge (seed k) i A) = f i A) ∧
      ((∀ i, 0 < f i (rankLowerSet a i)) → ∃ k, k.val = 0 ∧ seed k = a) := by
  induction K generalizing f a with
  | zero =>
    refine ⟨Fin.elim0, .nil, fun i A => by simp [rank_flow_value_zero f hf A i], ?_⟩
    intro pos
    obtain ⟨i⟩ := ‹Nonempty V›
    exact False.elim ((Nat.ne_of_gt (pos i)) (rank_flow_value_zero f hf _ i))
  | succ K ih =>
    have choose : ∃ r : Equiv.Perm V, (∀ i, 0 < f i (rankLowerSet r i)) ∧
        ((∀ i, 0 < f i (rankLowerSet a i)) → r = a) := by
      by_cases ha : ∀ i, 0 < f i (rankLowerSet a i)
      · exact ⟨a, ha, fun _ => rfl⟩
      obtain ⟨r, hr⟩ := positive_rank_path f hf (Nat.succ_pos K)
      exact ⟨r, hr, fun h => (ha h).elim⟩
    obtain ⟨r, pos, first⟩ := choose
    obtain ⟨rest, hr, split⟩ := hf.take_path r pos
    obtain ⟨tail, hg, edges, pref⟩ := ih hr r
    refine ⟨Fin.cons r tail, .cons r hg ?_, ?_, fun h => ⟨0, rfl, ?_⟩⟩
    · simpa only [edges] using pref
    · intro i A
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, edges]
      rw [Nat.add_comm, split]
    · simpa only [Fin.cons_zero] using first h

/-- Summing seeded edge indicators suffices for exact agreement on all menus. -/
theorem rankSeed_fits_of_counts {p : Equiv.Perm V → ℝ} {K : ℕ} (hK : 0 < K)
    {f : V → Finset V → ℕ} (loads : ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A)
    (seed : Fin K → Equiv.Perm V)
    (actual : ∀ i A, (∑ k, rankPathEdge (seed k) i A) = f i A) :
    rankMenuMass (pushMass seed (uniformVec (Fin K))) = rankMenuMass p := by
  apply funext
  intro S
  apply funext
  intro i
  refine (rankEdgeMass_eq_iff (pushMass seed (uniformVec (Fin K))) p).mp ?_ S i
  intro j A
  have h := uniform_rank_seed_edge_counts hK seed j A
  rw [actual j A, ← loads j A] at h
  exact mul_left_cancel₀ (ne_of_gt (Nat.cast_pos.2 hK : (0 : ℝ) < K)) h

/-- A seed value producing a ranking certifies at least one unit of its probability. -/
theorem rankSeed_unit_le {K : ℕ} (seed : Fin K → Equiv.Perm V)
    (k : Fin K) : (K : ℝ)⁻¹ ≤ pushMass seed (uniformVec (Fin K)) (seed k) := by
  have lower := single_le_sum
    (f := fun j => if seed j = seed k then uniformVec (Fin K) j else 0)
    (fun j _ => by simp only [uniformVec_apply]; split <;> positivity) (mem_univ k)
  simpa [pushMass, one_div] using lower

/-- A ranking with positive probability uses only positive edges in the scaled flow. -/
theorem rankFlow_positive_of_atom {p : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    {K : ℕ} (hK : 0 < K) {f : V → Finset V → ℕ}
    (loads : ∀ i A, (K : ℝ) * rankEdgeMass p i A = f i A)
    {r : Equiv.Perm V} (hr : 0 < p r) (i : V) : 0 < f i (rankLowerSet r i) := by
  have h := mul_pos (Nat.cast_pos.mpr hK : 0 < (K : ℝ))
    (hr.trans_le (rankAtom_le_rankEdgeMass p hp r i))
  rw [loads] at h
  exact_mod_cast h

/-- For each supported ranking a greedy fit can give it at least one unit.
The fit may depend on the ranking. -/
theorem greedyRankFits_one_unit [Nonempty V] {p : Equiv.Perm V → ℝ} (hp : IsProbVec p)
    {K : ℕ} (hK : 0 < K) (grid : RankMenuGrid p K) (r : Equiv.Perm V) :
    ∃ q ∈ greedyRankFits p K, 0 < p r → (K : ℝ)⁻¹ ≤ q r := by
  obtain ⟨f, hf, loads⟩ := exists_integralRankFlow p hp K grid
  obtain ⟨seed, hg, edges, pref⟩ := hf.greedy_prefer r
  refine ⟨_, ⟨seed, hg, rfl, rankSeed_fits_of_counts hK loads seed edges⟩, ?_⟩
  intro hr
  obtain ⟨k, _, hk⟩ := pref (rankFlow_positive_of_atom hp hK loads hr)
  simpa only [hk] using rankSeed_unit_le seed k

end RankingsWithoutFrequencies.Foundations.Choice
