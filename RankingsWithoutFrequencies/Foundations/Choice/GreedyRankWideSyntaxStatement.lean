module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinStatement

@[expose] public section

/-! # Exact budgets for strict comparisons and finite support reports -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakJoin
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

/-- A finite set of realized answer vectors on the queried coordinates.
The tag is the very query chosen by the strategy. -/
noncomputable def profileReport (w : X → I → Bool) (A : Finset X) (S : Finset I) :
    Σ U : Finset I, Finset (↥U → Bool) :=
  ⟨S,profiles w S A⟩

/-- An adaptive strategy receiving sets of answer vectors with no
labels or frequencies. Only runs on populations in W need to obey the
query budget and width. -/
def ProfileSolves {O : Type*} (w : X → I → Bool) (W : Set (Finset X))
    (good : Finset X → O → Prop) (t q : ℕ) : Prop :=
  ∃ T : QueryTree (Finset I) (Σ U : Finset I, Finset (↥U → Bool)) O,
    ∀ A ∈ W, let r := profileReport w A
      T.depth r ≤ q ∧ (∀ S ∈ T.queries r, S.card ≤ t) ∧ good A (T.run r)

/-- A strict comparison reports one exactly when the first named
alternative ranks above the second. Higher ranks win. P specifies
which ordered pairs can be requested. -/
def rankStrictBit {V : Type*} [LinearOrder V] (P : V × V → Prop)
    (r : Equiv.Perm V) (p : {i // P i}) : Bool :=
  decide (r p.1.2 < r p.1.1)

end WeakBatch

open WeakBatch

/-- For any tests, the finite sets of answer vectors and their
cylinders give exactly the same attainable worst-case budgets, including
the difference between checking class members and checking every oracle. -/
def WeakBatchProfileEquivalence (X I O : Type*) : Prop :=
  ∀ (w : X → I → Bool) (W : Set (Finset X)) (good : Finset X → O → Prop)
    (t q : ℕ), Solves w W good t q ↔ ProfileSolves w W good t q

/-- For every class, output criterion, comparison width, and query
budget, unrestricted comparison bits are equivalent both to strict
ordered comparisons of distinct names and to just one orientation of
each unordered pair. Both strict models receive finite sets of vectors
on exactly the chosen coordinates. -/
def GreedyRankWideSyntax (V O : Type*) [LinearOrder V] : Prop :=
  ∀ (W : Set (Finset (Equiv.Perm V))) (good : Finset (Equiv.Perm V) → O → Prop)
    (t q : ℕ),
    (Solves rankComparisonBit W good t q ↔
      ProfileSolves (rankStrictBit (fun p => p.1 ≠ p.2)) W good t q) ∧
    (Solves rankComparisonBit W good t q ↔
      ProfileSolves (rankStrictBit (fun p => p.1 < p.2)) W good t q)

end RankingsWithoutFrequencies.Foundations.Choice
