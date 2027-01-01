module

public import RankingsWithoutFrequencies.Foundations.Choice.UniformRankMenuSeedStatement
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! # Sharp loss in a linked event under uniform reconstruction of separate menu shares -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

/-- A tournament on `2 * K` vertices has one fixed vertex and `2 * K - 1` rotating vertices. -/
abbrev RoundRobinVertex (K : ℕ) := Option (Fin (2 * K - 1))

/-- The alternatives are `2 * K - 1` disjoint blocks of `K` symbols each. -/
abbrev RoundRobinAlternative (K : ℕ) := Fin (2 * K - 1) ×ₗ Fin K

/-- Each symbol at each round occurs at exactly two vertices. Every two vertices
agree in some round, and the entire vector of symbols identifies the vertex. -/
def RankMenuRoundRobinSchedule : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∃ code : Fin (2 * K - 1) → RoundRobinVertex K → Fin K,
    (∀ a j, (Finset.univ.filter (fun v => code a v = j)).card = 2) ∧
    (∀ v w, ∃ a, code a v = code a w) ∧
    Function.Injective (fun v a => code a v) ∧ ∃ j₀, ∀ a, code a none = j₀

/-- A uniform law on `2 * K` distinct rankings has all menu shares on the `1 / K` grid.
A linked event determined by the block favorites has probability one. Among empirical
laws of `K` people matching all menu shares its highest probability is exactly `1 / K`.
Every supported pair shares an edge of mass `1 / K`, and even among signed laws on
this support all menu reports determine the original weights. -/
def RankMenuRoundRobinSharp : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    ∃ (rank : RoundRobinVertex K → Equiv.Perm (RoundRobinAlternative K))
      (B : Fin (2 * K - 1) → RankMenu (RoundRobinAlternative K))
      (E : Set (Equiv.Perm (RoundRobinAlternative K))),
      let p := pushMass rank (uniformVec (RoundRobinVertex K))
      Function.Injective rank ∧ Fintype.card (RoundRobinVertex K) = 2 * K ∧ IsProbVec p ∧
      (∀ S i, ∃ m : ℕ, (K : ℝ) * rankMenuMass p S i = m) ∧
      (∀ a i, i ∈ (B a).1 ↔ (ofLex i).1 = a) ∧
      (∀ r s, (∀ a, rankMenuChoice r (B a) = rankMenuChoice s (B a)) → (r ∈ E ↔ s ∈ E)) ∧
      eventMass p E = 1 ∧
      (∀ seed : Fin K → Equiv.Perm (RoundRobinAlternative K),
        let q := pushMass seed (uniformVec (Fin K))
        (∀ S i, rankMenuMass q S i = rankMenuMass p S i) → eventMass q E ≤ 1 / (K : ℝ)) ∧
      (∃ seed : Fin K → Equiv.Perm (RoundRobinAlternative K),
        let q := pushMass seed (uniformVec (Fin K))
        (∀ S i, rankMenuMass q S i = rankMenuMass p S i) ∧ eventMass q E = 1 / (K : ℝ)) ∧
      (∀ v w, v ≠ w → ∃ i A, rankLowerSet (rank v) i = A ∧ rankLowerSet (rank w) i = A ∧
        rankEdgeMass p i A = 1 / (K : ℝ)) ∧
      ∀ q : Equiv.Perm (RoundRobinAlternative K) → ℝ,
        (∀ r, r ∉ Set.range rank → q r = 0) →
        (∀ S i, rankMenuMass q S i = rankMenuMass p S i) → q = p

end RankingsWithoutFrequencies.Foundations.Choice
