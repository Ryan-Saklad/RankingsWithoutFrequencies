module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCostStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSortStatement

@[expose] public section

/-! # A uniform two-sided query bound at all sufficient widths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- Explicit coefficient multiplying the logarithmic ratio scale
when individual gap sorting has depth coefficient C. -/
noncomputable def WeakJoin.wideUpperConstant (C : ℝ) := 1913 * (134 + 18*C)

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- With one comparison for each unordered pair, one weak query
determines every support, regardless of size. -/
def GreedyRankWideSingle : Prop :=
  ∀ t : ℕ, (Fintype.card V).choose 2 ≤ t →
    Solves (rankComparisonBit (V := V)) Set.univ (fun A out => out = A) t 1

/-- Narrow widths, dense populations, and widths fitting a complete
ranking all admit the logarithmic ratio bound without any parallel
sorting premise. -/
def GreedyRankWideEasy : Prop :=
  let n := Fintype.card V
  ∀ k t : ℕ, 1 ≤ n → 1 ≤ k → Admissible t k →
    (t ≤ k ∨ n ≤ 40*k ∨ n.choose 2 ≤ t) →
    ∃ q : ℕ, Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t q ∧
      (q : ℝ) ≤ 1913 * 16 * wideLogScale n k t

/-- The upper bound applies to every admissible class, with explicit
dependence on the cost coefficient of individual parallel sorting. -/
def GreedyRankWideUpper (C : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ k t : ℕ, 1 ≤ n → 1 ≤ k → Admissible t k →
    ∃ q : ℕ, Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t q ∧
      (q : ℝ) ≤ wideUpperConstant C * wideLogScale n k t

/-- At every width above the respective uniform threshold, the least
worst-case query count of any successful deterministic adaptive strategy
is between Ψ/26 and 1913(134+18C)Ψ. Known size excludes the full ranking
space. The capped class consists of nonempty populations. -/
def GreedyRankWide (C : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ k t : ℕ, 2 ≤ n → 1 ≤ k →
    let bound (W : Set (Finset (Equiv.Perm V))) (v : ℕ) :=
      v ≤ t → ∃ q : ℕ, IsLeast {q | Solves rankComparisonBit W (fun A out => out = A) t q} q ∧
        wideLogScale n k t ≤ 26 * (q : ℝ) ∧
        (q : ℝ) ≤ wideUpperConstant C * wideLogScale n k t
    (k < Nat.factorial n → bound {A | A.card = k} (knownWidth k)) ∧
      bound {A | A.Nonempty ∧ A.card ≤ k} (capWidth k)

universe u

/-- One pair of absolute positive constants works for every finite
ordered type of names, every size parameter, and every width above the
uniform threshold in each of the two models. -/
def GreedyRankWideUniform : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ W : Type u, [Fintype W] → [LinearOrder W] → GreedyRankWide W C

end RankingsWithoutFrequencies.Foundations.Choice
