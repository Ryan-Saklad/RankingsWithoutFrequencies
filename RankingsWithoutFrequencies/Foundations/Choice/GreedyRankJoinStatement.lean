module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement

/-! # Extending a support of joint profiles under a weak binary oracle

A list records which coordinates have been asked. Their order and
repetitions do not affect the set of observed profiles. The first
component of an answer lists certified words, the second contains the
remaining candidates. Cost counts whole weak queries, with no bound
on computation between them.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

/-- Distinct joint words on the coordinates of the list. -/
noncomputable def profiles (w : X → I → Bool) (L : Finset I) (A : Finset X) :
    Finset (↥L → Bool) := A.image (code w L)

/-- A lower list and a list of possible additions. -/
abbrev Lists (L : Finset I) := Finset (↥L → Bool) × Finset (↥L → Bool)

/-- Every certified word occurs and any other occurring word is among
at most r optional candidates. -/
def Covers {L : Finset I} (s : Finset (↥L → Bool)) (r : ℕ) (p : Lists L) : Prop :=
  p.1 ⊆ s ∧ s ⊆ p.1 ∪ p.2 ∧ p.2.card ≤ r

/-- At most one optional word remains. A population bound of t+1 or
less permits exact recovery even for a list that need not separate. -/
def tolerance (t k : ℕ) : ℕ := if k ≤ t+1 then 0 else 1

/-- Relearning the support on up to 3t coordinates with at most 28
optional words costs at most 13950 weak queries. -/
def Short (w : X → I → Bool) : Prop :=
  ∀ (t : ℕ) (L : Finset I), 512 ≤ t → L.card ≤ 3*t →
    Solves w {A | A.card ≤ 2*t}
      (fun A => Covers (profiles w L A) 28) t 13950

/-- Add up to t tests to a list of arbitrary length. An upper list
of at most 2t+1 old words suffices. No lower list or knowledge of the
actual number of distinct profiles is required. -/
def Extend (w : X → I → Bool) : Prop :=
  ∀ (t k : ℕ) (L Y : Finset I) (prior : Finset (↥L → Bool)),
    512 ≤ t → k ≤ 2*t → Y.card ≤ t → prior.card ≤ 2*t+1 →
    Solves w {A | A.card ≤ k ∧ profiles w L A ⊆ prior}
      (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k)) t 14000

/-- At a separating final list, an exact population count removes the
last optional profile. -/
def Final (w : X → I → Bool) : Prop :=
  ∀ (t k : ℕ) (L Y : Finset I) (prior : Finset (↥L → Bool)),
    512 ≤ t → k ≤ 2*t → Y.card ≤ t → prior.card ≤ 2*t+1 →
    Function.Injective (code w (L ∪ Y)) →
    Solves w {A | A.card = k ∧ profiles w L A ⊆ prior}
      (fun A out => out = profiles w (L ∪ Y) A) t 14000

end WeakJoin

/-- Constant-query screening for arbitrary binary observations. -/
def WeakJoinShort (X I : Type*) : Prop := ∀ w : X → I → Bool, WeakJoin.Short w

/-- Bounded-cost support extension, with exact recovery at a separating
last batch when the population size is known. -/
def WeakJoinExtend (X I : Type*) : Prop :=
  ∀ w : X → I → Bool, WeakJoin.Extend w ∧ WeakJoin.Final w

/-- Extending weak pair-comparison profiles of a population of strict rankings. -/
def GreedyRankJoin (V : Type*) [LinearOrder V] : Prop :=
  WeakJoin.Extend (rankComparisonBit (V := V)) ∧ WeakJoin.Final (rankComparisonBit (V := V))

end RankingsWithoutFrequencies.Foundations.Choice
