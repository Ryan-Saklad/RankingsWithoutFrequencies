module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinStatement

/-! # Weak-query simulation after a shared list of tests -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Sequence
open WeakBatch

/-- An individual is recovered by reading a shared list L and then a
decision tree chosen from the observed profile. If that continuation
needs d binary queries, simulating all individuals together costs at
most 28000 weak queries per step after L has been read. Only paths of
actual individuals need obey the individual depth bound. -/
def WeakJoin.Adaptive {X I : Type*} (w : X → I → Bool) : Prop :=
  ∀ (t k n d : ℕ) (L : Finset I) (T : (↥L → Bool) → QueryTree I Bool X),
    512 ≤ t → k ≤ 2*t → L.card ≤ (n+1)*t →
    (∀ x, (T (code w L x)).run (w x) = x ∧ (T (code w L x)).depth (w x) ≤ d) →
    Solves w {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (14000*(n+1) + 28000*d)

/-- Simulate an individual adaptive procedure after a fixed prefix, for
arbitrary binary test systems. -/
def WeakJoinAdaptive (X I : Type*) : Prop :=
  ∀ w : X → I → Bool, WeakJoin.Adaptive w

/-- Apply the adaptive simulation to individual comparison procedures
for strict rankings. -/
def GreedyRankJoinAdaptive (V : Type*) [LinearOrder V] : Prop :=
  WeakJoin.Adaptive (rankComparisonBit (V := V))

end RankingsWithoutFrequencies.Foundations.Choice
