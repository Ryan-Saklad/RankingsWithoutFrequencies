module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteStrategy
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRandomCost
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakBeyondLoss
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakDivision
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakHidden
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakInsertion
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOddBoundary
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartial
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakWidthScale
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCost
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSyntax
public import RankingsWithoutFrequencies.Complexity.Reductions.GreedyRankWideUniform

/-! # Rankings without frequencies

A query puts up to `t` comparisons to everyone. Its reply records the joint answer
patterns that occur. The unknown population is a set of distinct strict rankings.
A deterministic strategy may adapt to every previous reply.

The finite identification thresholds include the cutoff at `n − 1`. The query
upper bounds start at the respective uniform thresholds. Loss counts the actual
rankings absent from an estimate of the prescribed size.
-/

@[expose] public section

noncomputable section

namespace RankingsWithoutFrequencies.Main

open scoped symmDiff
open MeasureTheory

universe u

abbrev Population (V : Type*) := Finset (Equiv.Perm V)
abbrev Query (V : Type*) := Finset (V × V)
abbrev Reply (V : Type*) := Set (V × V → Bool)

variable {V : Type u}

/-- Higher scores rank first. A bit says the second name scores at least as
high as the first. Comparing a name to itself gives a constant bit. -/
def bit [LinearOrder V] (r : Equiv.Perm V) (p : V × V) : Bool := decide (r p.1 ≤ r p.2)

/-- All extensions of the observed patterns. Bits outside the query are unrestricted. -/
def answer [LinearOrder V] (A : Population V) (S : Query V) : Reply V :=
  {b | ∃ r ∈ A, ∀ p ∈ S, bit r p = b p}

/-- The two populations give the same reply to every permitted query. -/
def Agree [LinearOrder V] (t : ℕ) (A B : Population V) : Prop :=
  ∀ S : Query V, S.card ≤ t → ∀ b, b ∈ answer A S ↔ b ∈ answer B S

/-- A well-founded decision tree. Every branch chooses a query or returns an estimate. -/
inductive Strategy (Q R E : Type u) where
  | stop (estimate : E)
  | ask (S : Q) (next : R → Strategy Q R E)

/-- The queries asked in order, including repetitions, and the final estimate. -/
def Strategy.play {Q R E : Type u} (oracle : Q → R) : Strategy Q R E → List Q × E
  | .stop E => ([], E)
  | .ask S next =>
    let tail := play oracle (next (oracle S))
    (S :: tail.1, tail.2)

/-- One deterministic strategy meets both budgets on every path and achieves
the required output condition for all populations in W. -/
def Achieves [LinearOrder V] (W : Set (Population V)) (good : Population V → Population V → Prop)
    (t q : ℕ) : Prop :=
  ∃ T : Strategy (Query V) (Reply V) (Population V),
    (∀ a, (T.play a).1.length ≤ q ∧ ∀ S ∈ (T.play a).1, S.card ≤ t) ∧
    ∀ A ∈ W, good A (T.play (answer A)).2

def Recovers [LinearOrder V] (W : Set (Population V)) (t q : ℕ) : Prop :=
  Achieves W (fun A E => E = A) t q

abbrev StrictQuery (P : V × V → Prop) := Finset {p // P p}
abbrev Report (P : V × V → Prop) := Σ S : StrictQuery P, Finset (↥S → Bool)

/-- Each vector records first-name wins on the queried pairs, with duplicates removed. -/
def report [LinearOrder V] (P : V × V → Prop) (A : Population V) (S : StrictQuery P) :
    Report P := by
  classical
  exact ⟨S, A.image (fun r (p : ↥S) => decide (r p.1.1.2 < r p.1.1.1))⟩

/-- On each admissible input the strategy must obey both budgets and return a valid estimate. -/
def StrictAchieves [LinearOrder V] (P : V × V → Prop) (W : Set (Population V))
    (good : Population V → Population V → Prop) (t q : ℕ) : Prop :=
  ∃ T : Strategy (StrictQuery P) (Report P) (Population V), ∀ A ∈ W,
    let path := T.play (report P A)
    path.1.length ≤ q ∧ (∀ S ∈ path.1, S.card ≤ t) ∧ good A path.2

/-- A random seed chooses a deterministic tree. Each population has success
probability at least two thirds. Every seed respects the budgets on that population. -/
def RandomRecovery [LinearOrder V] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Set (Population V)) (t q : ℕ) : Prop :=
  ∃ T : Ω → Strategy (Query V) (Reply V) (Population V), ∀ A ∈ W,
    (∀ s, ((T s).play (answer A)).1.length ≤ q ∧
      ∀ S ∈ ((T s).play (answer A)).1, S.card ≤ t) ∧
    MeasurableSet {s | ((T s).play (answer A)).2 = A} ∧
    2 ≤ 3 * μ {s | ((T s).play (answer A)).2 = A}

/-- The output may be any set of size k. It must miss at most d true rankings. -/
def Estimates (V : Type*) [Fintype V] [LinearOrder V] (k t q d : ℕ) : Prop :=
  Achieves {A : Population V | A.card = k} (fun A E => E.card = k ∧ (A \ E).card ≤ d) t q

def known (k : ℕ) : ℕ := max (Nat.log 2 k + 1) ((k + 1) / 2)
def capped (k : ℕ) : ℕ := max (Nat.log 2 k + 1) (k - 1)

def G (n k : ℕ) : ℝ := 1 + (n : ℝ) * Real.logb 2 (1 + (n : ℝ) / k)
def Ψ (n k t : ℕ) : ℝ :=
  1 + Real.logb 2 (1 + (n : ℝ) / k) / Real.logb 2 (1 + (t : ℝ) / (k * n))

def admissibleRadius (t k r : ℕ) : Prop := 2*r ≤ t+1 ∧ 2*r*(t+1)+1 ≤ k + 2*r*r

/-- Population sizes covered by the exact loss formula. -/
def lossRange (t k : ℕ) : Prop :=
  (4 ≤ t ∧ k ≤ (t+1)*(t+1)/2 + 1) ∨ (t = 3 ∧ k ≤ 7) ∨
    (5 ≤ t ∧ Odd t ∧ k ≤ (t+1)^2/2 + ((t-1) ⌈/⌉ 3))

/-- The greatest r with 2r ≤ t + 1 and 2r(t + 1 − r) + 1 ≤ k. -/
def radius (t k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (admissibleRadius t k) (t+1)

variable [Fintype V] [LinearOrder V]

open RankingsWithoutFrequencies.Foundations.Choice

section Bridge

open RankingsWithoutFrequencies.Foundations.Sequence

variable {Q R E : Type u}

private def encode : Strategy Q R E → QueryTree Q R E
  | .stop E => .done E
  | .ask S next => .ask S fun b => encode (next b)

private def decode : QueryTree Q R E → Strategy Q R E
  | .done E => .stop E
  | .ask S next => .ask S fun b => decode (next b)

private theorem encode_play (T : Strategy Q R E) (a : Q → R) :
    (encode T).queries a = (T.play a).1 ∧ (encode T).run a = (T.play a).2 := by
  induction T with
  | stop => exact ⟨rfl,rfl⟩
  | ask S next ih => exact ⟨congrArg (List.cons S) (ih (a S)).1, (ih (a S)).2⟩

private theorem decode_play (T : QueryTree Q R E) (a : Q → R) :
    ((decode T).play a).1 = T.queries a ∧ ((decode T).play a).2 = T.run a := by
  induction T with
  | done => exact ⟨rfl,rfl⟩
  | ask S next ih => exact ⟨congrArg (List.cons S) (ih (a S)).1, (ih (a S)).2⟩

variable {U : Type*} [LinearOrder U]

private theorem achieves_iff (W : Set (Population U)) (good : Population U → Population U → Prop)
    (t q : ℕ) : Achieves W good t q ↔ WeakBatch.Solves rankComparisonBit W good t q := by
  constructor
  · rintro ⟨T,budget,ok⟩
    refine ⟨encode T, fun a => ?_, fun A ha => ?_⟩
    · rw [QueryTree.depth, (encode_play T a).1]
      exact budget a
    · rw [(encode_play T _).2]
      exact ok A ha
  · rintro ⟨T,budget,ok⟩
    refine ⟨decode T, fun a => ?_, fun A ha => ?_⟩
    · rw [(decode_play T a).1]
      exact budget a
    · rw [(decode_play T _).2]
      exact ok A ha

private theorem strict_iff (P : U × U → Prop) (W : Set (Population U))
    (good : Population U → Population U → Prop) (t q : ℕ) :
    StrictAchieves P W good t q ↔ WeakBatch.ProfileSolves (WeakBatch.rankStrictBit P) W good t q := by
  constructor
  · rintro ⟨T,ok⟩
    refine ⟨encode T, fun A ha => ?_⟩
    dsimp only
    rw [QueryTree.depth, (encode_play T _).1, (encode_play T _).2]
    exact ok A ha
  · rintro ⟨T,ok⟩
    refine ⟨decode T, fun A ha => ?_⟩
    dsimp only
    rw [(decode_play T _).1, (decode_play T _).2]
    exact ok A ha

private theorem random_to {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Set (Population U)} {t q : ℕ} (h : RandomRecovery μ W t q) :
    WeakBatch.RandomRecovery μ rankComparisonBit W t q := by
  obtain ⟨T,ok⟩ := h
  refine ⟨fun s => encode (T s),fun A ha => ?_⟩
  have paths (s : Ω) := (encode_play (T s) (WeakBatch.reply rankComparisonBit A)).1
  have outputs (s : Ω) := (encode_play (T s) (WeakBatch.reply rankComparisonBit A)).2
  simp only [QueryTree.depth, paths, outputs]
  exact ok A ha

end Bridge

/-- Exact identification at every number of names, for known size and a size cap. -/
theorem identification_width (k t : ℕ) (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) :
    let n := Fintype.card V
    (k < Nat.factorial n →
      ((∀ A B : Population V, A.card = k → B.card = k → Agree t A B → A = B) ↔
        min (known k) (n-1) ≤ t)) ∧
    ((∀ A B : Population V, A.Nonempty → B.Nonempty → A.card ≤ k → B.card ≤ k →
      Agree t A B → A = B) ↔ min (capped k) (n-1) ≤ t) := by
  simp only [known, capped, ← WeakJoin.knownWidth_eq_max hk, ← WeakJoin.capWidth_eq_max hk]
  exact greedyRankFiniteWidth (V := V) k t hn hk

omit [Fintype V] in
/-- The same budgets are attainable when the reply is just a finite set of
vectors on distinct names, even with one orientation per unordered pair. -/
theorem strict_comparisons (W : Set (Population V)) (good : Population V → Population V → Prop)
    (t q : ℕ) :
    (Achieves W good t q ↔ StrictAchieves (fun p => p.1 ≠ p.2) W good t q) ∧
    (Achieves W good t q ↔ StrictAchieves (fun p => p.1 < p.2) W good t q) := by
  simp only [achieves_iff, strict_iff]
  exact greedyRankWideSyntax W good t q

/-- The same two thresholds characterize existence of a finite adaptive strategy. -/
theorem recovery_width (k t : ℕ) (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) :
    let n := Fintype.card V
    (k < Nat.factorial n → ((∃ q, Recovers {A : Population V | A.card = k} t q) ↔
      min (known k) (n-1) ≤ t)) ∧
    ((∃ q, Recovers {A : Population V | A.Nonempty ∧ A.card ≤ k} t q) ↔
      min (capped k) (n-1) ≤ t) := by
  simp only [known, capped, ← WeakJoin.knownWidth_eq_max hk, ← WeakJoin.capWidth_eq_max hk,
    Recovers, achieves_iff]
  exact greedyRankFiniteStrategy (V := V) k t hn hk

/-- A single strategy at width n−1 recovers all nonempty populations without
knowing their size. Its cost depends on the actual number of rankings. -/
theorem insertion_budget :
    let n := Fintype.card V
    ∃ T : Strategy (Query V) (Reply V) (Population V),
      (∀ a, ∀ S ∈ (T.play a).1, S.card ≤ n-1 ∧ ∀ p ∈ S, p.1 ≠ p.2) ∧
      ∀ A : Population V, A.Nonempty →
        (T.play (answer A)).2 = A ∧ (T.play (answer A)).1.length ≤ A.card * ((n+1).choose 2-1) := by
  obtain ⟨T,width,ok⟩ := greedyRankWeakInsertion (V := V)
  refine ⟨decode T, fun a => ?_, fun A ha => ?_⟩
  · rw [(decode_play T a).1]
    exact width a
  · rw [(decode_play T _).1, (decode_play T _).2]
    exact ok A ha

/-- From the uniform threshold up to width k, the least query count lies
between G/20 and 5739G. The two one-sided bounds apply on larger ranges. -/
theorem query_bounds (k t : ℕ) (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) :
    let n := Fintype.card V
    let bounds (W : Set (Population V)) (v : ℕ) :=
      (v ≤ t → ∃ q, Recovers W t q ∧ (q : ℝ) ≤ 5739 * G n k) ∧
      (t ≤ k → ∀ q, Recovers W t q → G n k ≤ 20 * (q : ℝ))
    (k < Nat.factorial n → bounds {A | A.card = k} (known k)) ∧
      bounds {A | A.Nonempty ∧ A.card ≤ k} (capped k) := by
  simp only [known, capped, ← WeakJoin.knownWidth_eq_max hk, ← WeakJoin.capWidth_eq_max hk,
    Recovers, achieves_iff]
  have upper := (greedyRankWideCost (V := V)).1 k t hn hk
  have lower := (greedyRankWideCost (V := V)).2 k t
  exact ⟨fun room => ⟨upper.1, fun ht q plan => (lower q hn hk ht (.inl ⟨room,plan⟩)).1⟩,
    ⟨upper.2, fun ht q plan => (lower q hn hk ht (.inr plan)).1⟩⟩

/-- The least query budget at every width above the uniform threshold,
including widths larger than k. The coefficient is independent of n, k and t. -/
theorem wide_queries (k t : ℕ) (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) :
    let n := Fintype.card V
    let C := 1 + 8 * (↑(141 * 10^62 : ℕ) : ℝ)
    let bound (W : Set (Population V)) (v : ℕ) :=
      v ≤ t → ∃ q : ℕ, IsLeast {b | Recovers W t b} q ∧ Ψ n k t ≤ 26 * (q : ℝ) ∧
        (q : ℝ) ≤ 1913 * (134 + 18*C) * Ψ n k t
    (k < Nat.factorial n → bound {A | A.card = k} (known k)) ∧
      bound {A | A.Nonempty ∧ A.card ≤ k} (capped k) := by
  simp only [known, capped, ← WeakJoin.knownWidth_eq_max hk, ← WeakJoin.capWidth_eq_max hk,
    Recovers, achieves_iff]
  exact RankingsWithoutFrequencies.Complexity.Reductions.greedyRankWideExplicit V k t hn hk

/-- Worst-case query lower bound for randomized recovery with per-input success. -/
theorem randomized_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k t q : ℕ) (hn : 32 ≤ Fintype.card V) (hk : 1 ≤ k) (ht : t ≤ k) :
    let n := Fintype.card V
    ((k < Nat.factorial n ∧ RandomRecovery μ {A : Population V | A.card = k} t q) ∨
      RandomRecovery μ {A : Population V | A.Nonempty ∧ A.card ≤ k} t q) →
      min (n*n ⌈/⌉ k) (n * (1 + Nat.clog 2 (n ⌈/⌉ k))) ≤ 30*q := by
  intro n h
  apply greedyRankRandomCost (V := V) (μ := μ) k t q hn hk ht
  rcases h with ⟨room,fixed⟩ | cap
  · exact .inl ⟨room,random_to fixed⟩
  · exact .inr (random_to cap)

/-- Indistinguishable populations share at least 1 + m(t+1) − m(m+1)/2
rankings. Equality is impossible at m ≥ t+3. -/
theorem common_part (t : ℕ) (A B : Population V) (different : A ≠ B) (same : Agree t A B) :
    let m := (A ∆ B).card
    let r := (A \ B).card
    2*(m*(t+1)+1) ≤ 2*(A ∩ B).card + m*(m+1) ∧
    (t+3 ≤ m → 2*(m*(t+1)+1) < 2*(A ∩ B).card + m*(m+1)) ∧
    (A.card = B.card → 2*r*(t+1)+1 ≤ A.card + 2*r*r) ∧
    (Disjoint A B → 2^t ≤ A.card ∧ 2^t ≤ B.card) := by
  have h : SameWeakPatterns rankComparisonBit t A B := same
  have sep := rankComparisonBit_injective (V := V)
  exact ⟨h.overlap sep different, weakPatternStrictOverlap _ sep t A B h,
    fun eq => weakPatternOverlap _ sep t _ A B eq different rfl h,
    fun dis => ⟨h.pow_le_of_disjoint sep dis different,
      h.symm.pow_le_of_disjoint sep dis.symm different.symm⟩⟩

/-- Every division through t+1 private rankings, the split of t+1 against one,
equal-size exchanges, and disjoint populations attain the respective bounds. -/
theorem common_part_attained (t : ℕ) (room : t+2 ≤ Fintype.card V) :
    (∀ a b : ℕ, 0 < a+b → (a+b ≤ t+1 ∨ (a = t+1 ∧ b = 1)) →
      ∃ A B : Population V, Agree t A B ∧ (A \ B).card = a ∧ (B \ A).card = b ∧
        2*(A ∩ B).card + (a+b)*(a+b+1) = 2*((a+b)*(t+1)+1)) ∧
    (∀ r : ℕ, 0 < r → 2*r ≤ t+1 →
      ∃ A B : Population V, Agree t A B ∧ A.card = B.card ∧ (A \ B).card = r ∧
        2*r*(t+1)+1 = A.card + 2*r*r) ∧
    ∃ A B : Population V, A.card = 2^t ∧ B.card = 2^t ∧ Disjoint A B ∧ A ≠ B ∧ Agree t A B := by
  obtain ⟨left,right⟩ := greedyRankWeakHidden t room
  exact ⟨left,right,(greedyRankFiniteWidthExamples t room).2.1⟩

/-- At t+2 private rankings, all divisions except those with a singleton
side require one additional common ranking. -/
theorem endpoint_overlap (t a b : ℕ) (ht : 1 ≤ t) (split : a+b = t+2)
    (room : t+2+(if a = 1 ∨ b = 1 then 0 else 1) ≤ Fintype.card V) :
    IsLeast {c : ℕ | ∃ A B : Population V, Agree t A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ (A ∩ B).card = c}
      ((t+1).choose 2 + if a = 1 ∨ b = 1 then 0 else 1) := by
  exact greedyRankWeakDivisionMinimum ht split room

/-- A consistent estimate lies within the quadratic radius throughout the
exact range and misses strictly fewer than k/t rankings when 4k ≤ t². -/
theorem pairwise_loss (t : ℕ) (A B : Population V) (ht : 2 ≤ t) (hk : 1 ≤ A.card)
    (same : Agree t A B) (equal : A.card = B.card) :
    (lossRange t A.card → (A \ B).card ≤ radius t A.card ∧
      (A.card + 4 ≤ 4*t → (A \ B).card ≤ 1)) ∧
    (4*A.card ≤ t*t → (A \ B).card * t < A.card) := by
  have sep := rankComparisonBit_injective (V := V)
  refine ⟨?_, (weakPatternPartial _ sep t A B same ht).2 equal hk⟩
  rintro (base | small | ⟨bound,odd,size⟩)
  · have h := weakPatternBoundary _ sep t A B same equal ⟨hk,.inl base⟩
    exact ⟨h.1.le_radius,h.2⟩
  · have h := weakPatternBoundary _ sep t A B same equal ⟨hk,.inr small⟩
    exact ⟨h.1.le_radius,h.2⟩
  · exact weakPatternOddBoundary _ sep t A B bound odd same equal hk size

/-- Exact minimax loss, including the longer interval for odd t. -/
theorem minimum_loss (t k d : ℕ) (room : t+2 ≤ Fintype.card V) (hk : 1 ≤ k)
    (size : lossRange t k) :
    (∃ q, Estimates V k t q d) ↔ radius t k ≤ d := by
  simp only [Estimates, achieves_iff]
  rcases size with base | small | ⟨ht,odd,cap⟩
  · exact greedyRankWeakMinimax t k d room ⟨hk,.inl base⟩
  · exact greedyRankWeakMinimax t k d room ⟨hk,.inr small⟩
  · exact greedyRankWeakOddMinimax t k d ht odd room hk cap

/-- At even widths the formula fails at the next size. At odd widths this
bound starts two sizes after the longer interval. -/
theorem loss_beyond_radius (t k : ℕ) :
    let n := Fintype.card V
    let forces (r : ℕ) := k+r ≤ Nat.factorial n → radius t k + 1 = r ∧
      ∀ q d, Estimates V k t q d → r ≤ d
    (4 ≤ t → Even t → t+3 ≤ n → t^2/2+t+2 ≤ k → forces (t/2+1)) ∧
    (5 ≤ t → Odd t → t+4 ≤ n → (t+1)^2/2 + ((t-1) ⌈/⌉ 3) + 2 ≤ k → forces ((t+3)/2)) := by
  simp only [Estimates, achieves_iff]
  constructor
  · intro ht even room size cap
    have h := (greedyRankWeakEvenLoss (V := V) t ht even room).2.2 k size cap
    exact ⟨h.1,h.2.2⟩
  · intro ht odd room size cap
    have h := (greedyRankWeakOddLoss (V := V) t ht odd room).2 k size cap
    exact ⟨h.1,h.2.2⟩

/-- At sizes at most one quarter of the squared width the optimal loss
is attainable with a specified finite query budget. -/
theorem partial_budget (t k d : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) (size : 4*k ≤ t*t) :
    let n := Fintype.card V
    let loss := if n ≤ t+1 then 0 else radius t k
    ((∃ q, Estimates V k t q d) ↔ loss ≤ d) ∧
      (loss ≤ d → Estimates V k t (8*k*((n*n) ⌈/⌉ t)) d) := by
  simp only [Estimates, achieves_iff]
  exact greedyRankWeakMostEight (V := V) t k d ht hk size

/-- Width ⌈2√k⌉ permits loss below √k/2. Widths with 5t² ≤ 2k force loss
at least k/10 for k ≥ 160 and at least k/2 names. -/
theorem square_root_width (k : ℕ) (hk : 1 ≤ k) :
    let t := ⌈2 * Real.sqrt k⌉₊
    let n := Fintype.card V
    (∃ d : ℕ, IsLeast {j | ∃ q, Estimates V k t q j} d ∧ (d : ℝ) < Real.sqrt k / 2 ∧
      Estimates V k t (8*k*((n*n) ⌈/⌉ t)) d) ∧
    (160 ≤ k → k ≤ 2*n → ∀ v q d, 5*v*v ≤ 2*k → Estimates V k v q d → k ≤ 10*d) := by
  simp only [Estimates, achieves_iff]
  exact greedyRankWeakWidthScaleEight (V := V) k hk

end RankingsWithoutFrequencies.Main
