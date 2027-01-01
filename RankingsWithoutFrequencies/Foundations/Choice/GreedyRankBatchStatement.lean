module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTree

/-! # Batching binary tests with an occurrence-only oracle

A query asks which joint patterns occur on the selected tests. Its answer
has no labels or frequencies. The ranking instance uses the comparison
oracle of Mao and Wu, *Learning Mixtures of Permutations*, Definition 2.2.
The cost counts whole queries, regardless of answer size or computation.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

/-- The prescribed cell on a finite set of coordinates. -/
def passes (w : X → I → Bool) (g : I → Bool) (E : Finset I) (x : X) : Prop :=
  ∀ i ∈ E, w x i = g i

/-- The reply is the cylinder of all extensions of all observed words on S.
Coordinates outside S carry no information. -/
def reply (w : X → I → Bool) (A : Finset X) (S : Finset I) : Set (I → Bool) :=
  {f | ∃ x ∈ A, passes w f S x}

/-- The answers on one batch, restricted to its coordinates. -/
def code (w : X → I → Bool) (Y : Finset I) (x : X) : ↥Y → Bool :=
  fun i => w x i.1

/-- Occurrence of a batch word inside a prescribed cell. -/
def occurs (w : X → I → Bool) (g : I → Bool) (E Y : Finset I)
    (A : Finset X) (y : ↥Y → Bool) : Prop :=
  ∃ x ∈ A, passes w g E x ∧ code w Y x = y

/-- The same weak answers on a fixed round of queries. -/
def Agree (w : X → I → Bool) (Q : Finset (Finset I)) (A B : Finset X) : Prop :=
  ∀ S ∈ Q, reply w A S = reply w B S

/-- Words whose certificates cost more than one bin. -/
noncomputable def heavy {Y : Finset I} (H : (↥Y → Bool) → Finset I) (a : ℕ) :
    Finset (↥Y → Bool) := univ.filter fun y => ¬ (H y).card ≤ a

/-- A correct answer either specifies the unique word in the cell or
exhibits a queried coordinate taking both possible values there. -/
def correct (w : X → I → Bool) (g : I → Bool) (E Y : Finset I)
    (A : Finset X) : ((↥Y → Bool) ⊕ ↥Y) → Prop
  | .inl y => ∀ x ∈ A, passes w g E x → code w Y x = y
  | .inr i => ∃ x ∈ A, ∃ z ∈ A,
      passes w g E x ∧ passes w g E z ∧ w x i.1 ≠ w z i.1

/-- One deterministic adaptive tree works for all populations in W.
Its depth and query widths are bounded even for inconsistent replies. -/
def Solves {O : Type*} (w : X → I → Bool) (W : Set (Finset X))
    (good : Finset X → O → Prop) (t n : ℕ) : Prop :=
  ∃ T : QueryTree (Finset I) (Set (I → Bool)) O,
    (∀ r, T.depth r ≤ n ∧ ∀ S ∈ T.queries r, S.card ≤ t) ∧
    ∀ A ∈ W, good A (T.run (reply w A))

/-- A nonempty cell defined by fewer than t conditions admits an
eighteen-query common-word-or-split strategy, uniformly over populations
of at most 2t members. No test-separation hypothesis is needed. -/
def Dichotomy (w : X → I → Bool) : Prop :=
  ∀ (g : I → Bool) (t : ℕ) (E Y : Finset I),
    2 ≤ t → E.card < t → Y.card ≤ t / 2 →
      Solves w {A | A.card ≤ 2*t ∧ ∃ x ∈ A, passes w g E x} (correct w g E Y) t 18

/-- In the main walk a side containing at least t known members can be
left untested, even if there are no unknown members on that side. -/
def walkCorrect (w : X → I → Bool) (t : ℕ) (T : Finset X) (Y : Finset I)
    (A : Finset X) : ((↥Y → Bool) ⊕ ↥Y) → Prop
  | .inl y => ∀ x ∈ A, x ∉ T → code w Y x = y
  | .inr i => ∀ b : Bool,
      t ≤ (T.filter fun x => w x i.1 = b).card ∨ ∃ x ∈ A, x ∉ T ∧ w x i.1 = b

/-- Each known member has a recorded test on which it disagrees with
every unknown member. Thirty-six weak queries either identify the common
batch word of all unknowns or produce a coordinate at which each side
contains an unknown member or is already known to have size at least t. -/
def Walk (w : X → I → Bool) : Prop :=
  ∀ (g : I → Bool) (t : ℕ) (T : Finset X) (e : ↥T → I) (Y : Finset I),
    2 ≤ t → T.card ≤ 2*t → Y.card ≤ t/2 → (∀ v : ↥T, w v.1 (e v) ≠ g (e v)) →
    Solves w {A | A.card ≤ 2*t ∧ T ⊆ A ∧ (∃ x ∈ A, x ∉ T) ∧
      ∀ x ∈ A, x ∉ T → passes w g (T.attach.image e) x} (walkCorrect w t T Y) t 36

end WeakBatch

open WeakBatch

/-- The first m queries compress the cell conditions into tests for each
batch word, with total size at most m times the population size. A second
round settles occurrence of every light word in all populations consistent
with both rounds. For m = 4 this covers up to 2t prescribed conditions. -/
def WeakBatchScreen (X I : Type*) : Prop :=
  ∀ (w : X → I → Bool) (g : I → Bool) (m t : ℕ) (E Y : Finset I),
    0 < m → 2 ≤ t → E.card ≤ m * (t - t/2) → Y.card ≤ t/2 →
    ∃ Q : Finset (Finset I), Q.card ≤ m ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ A : Finset X, ∃ H : (↥Y → Bool) → Finset I,
        (∀ y, H y ⊆ E) ∧ (∑ y, (H y).card) ≤ m * A.card ∧
        (∀ B, Agree w Q A B → ∀ x ∈ B,
          passes w g E x ↔ passes w g (H (code w Y x)) x) ∧
        (A.card ≤ 2*t → ∃ P : Finset (Finset I),
          P.card + 2 * (heavy H (t - t/2)).card ≤ 8*m ∧ (∀ S ∈ P, S.card ≤ t) ∧
          ∀ B C, Agree w Q A B → Agree w Q A C → Agree w P B C →
            ∀ y, (H y).card ≤ t - t/2 → (occurs w g E Y B y ↔ occurs w g E Y C y))

/-- Uniform bounded-cost dichotomy for arbitrary binary observations. -/
def WeakBatchDichotomy (X I : Type*) : Prop :=
  ∀ w : X → I → Bool, Dichotomy w

/-- Bounded-cost main-walk alternative for arbitrary binary observations. -/
def WeakBatchWalk (X I : Type*) : Prop :=
  ∀ w : X → I → Bool, Walk w

/-- Common comparisons or a separating comparison for an unknown finite
population of strict rankings, using eighteen weak comparison queries. -/
def GreedyRankBatch (V : Type*) [LinearOrder V] : Prop :=
  Dichotomy (rankComparisonBit (V := V))

/-- The main-walk alternative for the same weak comparison oracle. -/
def GreedyRankBatchWalk (V : Type*) [LinearOrder V] : Prop :=
  Walk (rankComparisonBit (V := V))

end RankingsWithoutFrequencies.Foundations.Choice
