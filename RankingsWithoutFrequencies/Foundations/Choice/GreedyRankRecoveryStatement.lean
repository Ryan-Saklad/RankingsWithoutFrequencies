module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallStatement
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Matching query bounds for recovery from sets of joint comparisons -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- The common query scale for positive support size k or size cap k on n names. -/
def WeakJoin.recoveryScale (n k : ℕ) : ℕ :=
  min (n*n ⌈/⌉ k) (n * (1 + Nat.clog 2 (n ⌈/⌉ k)))

/-- For known support size or an upper bound on size, the respective uniform
comparison width suffices within a constant factor of the common query scale.
The lower bound applies to every deterministic adaptive strategy using at most
k comparisons per query. The known-size case excludes the full ranking space. -/
def GreedyRankRecovery (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k : ℕ, 32 ≤ n → 1 ≤ k →
    let bounds (W : Set (Finset (Equiv.Perm V))) (width : ℕ) :=
      (∀ t : ℕ, width ≤ t →
        Solves rankComparisonBit W (fun A out => out = A) t (2111152 * recoveryScale n k)) ∧
      ∀ t q : ℕ, t ≤ k → Solves rankComparisonBit W (fun A out => out = A) t q →
        recoveryScale n k ≤ 60*q
    (k < Nat.factorial n → bounds {A | A.card = k} (knownWidth k)) ∧
      bounds {A | A.card ≤ k} (capWidth k)

end RankingsWithoutFrequencies.Foundations.Choice
