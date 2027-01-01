module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefixStatement

@[expose] public section

/-! # Query counts for learning and extending a set of profiles -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

variable (X I : Type*)

/-- Prune possible words at one query per excess candidate. Every
certified input word stays certified and no new possible word appears. -/
def WeakJoinTrackedPruning : Prop :=
  ∀ (w : X → I → Bool) (t k : ℕ) (L : Finset I) (C U : Finset (↥L → Bool)),
    k ≤ 2*t → U.card ≤ t+1 →
    Solves w {A | A.card ≤ k ∧ C ⊆ profiles w L A ∧ profiles w L A ⊆ C ∪ U}
      (fun A p => Covers (profiles w L A) (tolerance t k) p ∧ Disjoint p.1 p.2 ∧
        C ⊆ p.1 ∧ p.1 ∪ p.2 ⊆ C ∪ U ∧ (p.1 ∪ p.2).card ≤ k)
      t (U.card - tolerance t k)

/-- A single added coordinate costs at most k+1 queries. Each reported
word has a realizable predecessor in the initial upper list. -/
def WeakJoinTrackedAppend : Prop :=
  ∀ (w : X → I → Bool) (t k : ℕ) (L : Finset I) (prior : Finset (↥L → Bool)) (i : I),
    Admissible t k → prior.card ≤ k →
    Solves w {A | A.card ≤ k ∧ profiles w L A ⊆ prior}
      (fun A p => Covers (profiles w (insert i L) A) (tolerance t k) p ∧
        Tracks w prior p ∧ (p.1 ∪ p.2).card ≤ k) t (k+1)

/-- At width at least 232, a short list of at most three times the
width needs at most 1913 queries. No size equality is needed. -/
def WeakJoinShortList : Prop :=
  ∀ (w : X → I → Bool) (t k : ℕ) (L : Finset I), 232 ≤ t → k ≤ 2*t → L.card ≤ 3*t →
    Solves w {A | A.card ≤ k}
      (fun A p => Covers (profiles w L A) (tolerance t k) p ∧
        Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card ≤ k) t 1913

/-- A batch can extend a list of up to 2t+1 candidates even in the
absence of certified profiles. -/
def WeakJoinTrackedBatch : Prop :=
  ∀ (w : X → I → Bool) (t k : ℕ) (L Y : Finset I) (prior : Finset (↥L → Bool)),
    232 ≤ t → k ≤ 2*t → Y.card ≤ t → prior.card ≤ 2*t+1 →
    Solves w {A | A.card ≤ k ∧ profiles w L A ⊆ prior}
      (fun A p => Covers (profiles w (L ∪ Y) A) (tolerance t k) p ∧
        Tracks w prior p ∧ (p.1 ∪ p.2).card ≤ k) t 1913

/-- Extending by up to t tests costs the smaller of 1913 and the
one-bit budget. The entering state need only cover the true words. -/
def WeakJoinRound : Prop :=
  ∀ (w : X → I → Bool) (t k : ℕ) (L Y : Finset I) (p : Lists L),
    Admissible t k → Y.card ≤ t →
    Solves w {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k) ∧
      Covers (profiles w L A) (tolerance t k) p}
      (fun A q => Covers (profiles w (L ∪ Y) A) (tolerance t k) q ∧
        Tracks w (p.1 ∪ p.2) q ∧ (q.1 ∪ q.2).card ≤ k) t (min 1913 ((k+1)*Y.card))

/-- Simulate any identifying individual tree with fixed initial
coordinates and at most d further queries on each real input. -/
def WeakJoinSimulation : Prop :=
  ∀ (w : X → I → Bool) (t k d : ℕ) (L : Finset I)
    (T : (↥L → Bool) → Sequence.QueryTree I Bool X), Admissible t k →
    (∀ x, (T (code w L x)).run (w x) = x ∧ (T (code w L x)).depth (w x) ≤ d) →
    Solves w {A | A.Nonempty ∧ A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (min 1913 ((k+1)*t) * ((L.card ⌈/⌉ t) + 2*d))

end RankingsWithoutFrequencies.Foundations.Choice
