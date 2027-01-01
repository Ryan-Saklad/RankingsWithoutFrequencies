module

public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTree
public import RankingsWithoutFrequencies.Foundations.Decision.Expectation

@[expose] public section

/-!
# Query-tree combinators and expected distinct queries

**Combinators.** `QueryTree.map` post-processes the output. `QueryTree.sequence ts`
runs a list of trees in order and returns their outputs; its run, queries and depth
are the lists of the parts (`run_sequence`, `queries_sequence`, `depth_sequence`).
`QueryTree.askList qs` asks the listed queries in order and returns the answers
(`run_askList`, `queries_askList`). `QueryTree.askAll qs default` asks them and
returns the oracle overwritten on the listed queries
(`run_askAll : … = fun q => if q ∈ qs then oracle q else default q`), and
`QueryTree.readThen qs default f` applies `f` to that function; when `f` depends only
on the listed queries it computes `f oracle` with exactly `qs.length` queries
(`run_readThen`, `depth_readThen`).

**Expected distinct queries.** A tree that does not query `v` on an oracle gives the
same output on every change of the oracle at `v` (`mem_distinctQueries_or_run_update`).
So if no output is acceptable both on a base oracle and on its change at `v`
(`separated`), every tree either queries `v` on the base, fails on the base, or fails
on the change (`mem_distinctQueries_or_bad`). Averaging over the seeds of a
randomized tree gives Nisan's randomized block-sensitivity bound

  `∑ v, (1 - P(fail on base) - P(fail on change at v)) ≤ E[#distinct queries on base]`

in each of the three encodings of a randomized tree used in the library: finite
seeds with probability weights (`expectation_card_distinctQueries_ge`), seeds drawn
from a measure (`lintegral_card_distinctQueries_ge`, with no measurability assumed of
the trees, only of the two failure events) and seeds drawn from a `PMF`
(`tsum_card_distinctQueries_ge`). Since distinct queries are at most the depth, each
bounds the expected depth as well.
-/

namespace RankingsWithoutFrequencies.Foundations.Sequence

namespace QueryTree

open Finset

universe u v w

variable {Q : Type u} {A : Type v} {O : Type w} {P : Type*}

/-! ### Combinators -/

/-- Post-process the output of a tree. -/
def map (f : O → P) (t : QueryTree Q A O) : QueryTree Q A P := t.bind fun o => .done (f o)

@[simp] theorem run_map (oracle : Q → A) (f : O → P) (t : QueryTree Q A O) :
    (t.map f).run oracle = f (t.run oracle) := by
  simp [map]

@[simp] theorem queries_map (oracle : Q → A) (f : O → P) (t : QueryTree Q A O) :
    (t.map f).queries oracle = t.queries oracle := by
  simp [map]

@[simp] theorem depth_map (oracle : Q → A) (f : O → P) (t : QueryTree Q A O) :
    (t.map f).depth oracle = t.depth oracle := by
  simp [depth]

/-- Run a list of trees in order and return their outputs. -/
def sequence : List (QueryTree Q A O) → QueryTree Q A (List O)
  | [] => .done []
  | t :: ts => t.bind fun o => (sequence ts).bind fun os => .done (o :: os)

@[simp] theorem run_sequence (oracle : Q → A) (ts : List (QueryTree Q A O)) :
    (sequence ts).run oracle = ts.map (run oracle) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sequence, ih]

@[simp] theorem queries_sequence (oracle : Q → A) (ts : List (QueryTree Q A O)) :
    (sequence ts).queries oracle = (ts.map (queries oracle)).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sequence, ih]

theorem depth_sequence (oracle : Q → A) (ts : List (QueryTree Q A O)) :
    (sequence ts).depth oracle = (ts.map (depth oracle)).sum := by
  simp only [depth, queries_sequence, List.length_flatten, List.map_map]
  rfl

/-- Ask the listed queries in order and return the answers. -/
def askList (qs : List Q) : QueryTree Q A (List A) :=
  sequence (qs.map fun q => .ask q .done)

@[simp] theorem run_askList (oracle : Q → A) (qs : List Q) :
    (askList qs).run oracle = qs.map oracle := by
  simp [askList, Function.comp_def]

@[simp] theorem queries_askList (oracle : Q → A) (qs : List Q) :
    (askList (A := A) qs).queries oracle = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa [askList, Function.comp_def] using ih

@[simp] theorem depth_askList (oracle : Q → A) (qs : List Q) :
    (askList (A := A) qs).depth oracle = qs.length := by
  simp [depth]

theorem distinctQueries_askList [DecidableEq Q] (oracle : Q → A) (qs : List Q) :
    (askList (A := A) qs).distinctQueries oracle = qs.toFinset := by
  simp [distinctQueries]

section AskAll

variable [DecidableEq Q]

/-- Ask the listed queries and return the oracle's answers written over `default`. -/
def askAll : List Q → (Q → A) → QueryTree Q A (Q → A)
  | [], default => .done default
  | q :: qs, default => .ask q fun a => askAll qs (Function.update default q a)

@[simp] theorem queries_askAll (oracle : Q → A) (qs : List Q) (default : Q → A) :
    (askAll qs default).queries oracle = qs := by
  induction qs generalizing default with
  | nil => rfl
  | cons q qs ih => simp [askAll, ih]

@[simp] theorem depth_askAll (oracle : Q → A) (qs : List Q) (default : Q → A) :
    (askAll qs default).depth oracle = qs.length := by
  simp [depth]

theorem run_askAll (oracle : Q → A) (qs : List Q) (default : Q → A) :
    (askAll qs default).run oracle = fun q => if q ∈ qs then oracle q else default q := by
  induction qs generalizing default with
  | nil => rfl
  | cons p qs ih =>
    funext q
    simp only [askAll, run_ask, ih, List.mem_cons]
    by_cases hq : q ∈ qs
    · simp [hq]
    · by_cases hp : q = p
      · subst hp; simp [hq]
      · simp [hq, hp]

/-- Read the listed queries into `default`, then apply `f`. -/
def readThen (qs : List Q) (default : Q → A) (f : (Q → A) → O) : QueryTree Q A O :=
  (askAll qs default).map f

/-- If `f` depends only on the listed queries, reading them computes `f` at the
oracle. -/
theorem run_readThen (oracle : Q → A) (qs : List Q) (default : Q → A) (f : (Q → A) → O)
    (local_ : ∀ g g' : Q → A, (∀ q ∈ qs, g q = g' q) → f g = f g') :
    (readThen qs default f).run oracle = f oracle := by
  rw [readThen, run_map, run_askAll]
  exact local_ _ _ fun q hq => by simp [hq]

@[simp] theorem queries_readThen (oracle : Q → A) (qs : List Q) (default : Q → A)
    (f : (Q → A) → O) : (readThen qs default f).queries oracle = qs := by
  simp [readThen]

@[simp] theorem depth_readThen (oracle : Q → A) (qs : List Q) (default : Q → A)
    (f : (Q → A) → O) : (readThen qs default f).depth oracle = qs.length := by
  simp [readThen]

end AskAll

/-! ### Distinct queries -/

section Distinct

variable [DecidableEq Q]

/-- A tree either queries `v` on `x` or gives the same output on every change of `x`
at `v`. -/
theorem mem_distinctQueries_or_run_update (t : QueryTree Q A O) (x : Q → A) (v : Q) (a : A) :
    v ∈ t.distinctQueries x ∨ t.run (Function.update x v a) = t.run x := by
  by_cases hv : v ∈ t.distinctQueries x
  · exact Or.inl hv
  · refine Or.inr (t.run_congr _ _ fun q hq => ?_).symm
    have ne : q ≠ v := fun h => hv (h ▸ List.mem_toFinset.mpr hq)
    exact (Function.update_of_ne ne ..).symm

/-- If no output is acceptable both on `base` and on its change at `v`, a tree queries
`v` on `base`, fails on `base`, or fails on the change. -/
theorem mem_distinctQueries_or_bad (t : QueryTree Q A O) (base change : Q → A)
    (bad : (Q → A) → O → Prop) (v : Q)
    (separated : ∀ z, bad base z ∨ bad (Function.update base v (change v)) z) :
    v ∈ t.distinctQueries base ∨ bad base (t.run base) ∨
      bad (Function.update base v (change v)) (t.run (Function.update base v (change v))) := by
  rcases mem_distinctQueries_or_run_update t base v (change v) with h | h
  · exact Or.inl h
  · rw [h]
    exact Or.inr (separated _)

variable [Fintype Q] {S : Type*}

open Classical in
/-- The pointwise form of the averaging bound: a tree that does not fail on `base`
queries every address whose change it does not fail on, so the number of addresses is
at most its distinct queries on `base` plus the addresses whose change it fails on. -/
theorem card_le_card_distinctQueries_add_card_bad (t : QueryTree Q A O) (base change : Q → A)
    (bad : (Q → A) → O → Prop)
    (separated : ∀ v z, bad base z ∨ bad (Function.update base v (change v)) z)
    (good : ¬ bad base (t.run base)) :
    Fintype.card Q ≤ (t.distinctQueries base).card +
      (Finset.univ.filter fun v => bad (Function.update base v (change v))
        (t.run (Function.update base v (change v)))).card := by
  rw [← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun v => bad (Function.update base v (change v))
        (t.run (Function.update base v (change v)))), add_comm]
  refine Nat.add_le_add_right (Finset.card_le_card fun v hv => ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases mem_distinctQueries_or_bad t base change bad v (separated v) with h | h | h
  · exact h
  · exact (good h).elim
  · exact (hv h).elim

open RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision in
/-- **Expected distinct queries, finite seeds.** -/
theorem expectation_card_distinctQueries_ge [Fintype S] (w : S → ℝ) (law : IsProbVec w)
    (tree : S → QueryTree Q A O) (base change : Q → A) (bad : (Q → A) → O → Prop)
    (separated : ∀ v z, bad base z ∨ bad (Function.update base v (change v)) z)
    {δ₀ : ℝ} {δ : Q → ℝ} (baseErr : eventMass w {s | bad base ((tree s).run base)} ≤ δ₀)
    (changeErr : ∀ v, eventMass w {s | bad (Function.update base v (change v))
      ((tree s).run (Function.update base v (change v)))} ≤ δ v) :
    ∑ v, (1 - δ₀ - δ v) ≤ expectation w (fun s => ((tree s).distinctQueries base).card) := by
  classical
  let x (v : Q) := Function.update base v (change v)
  let hit (v : Q) (s : S) : ℝ := if v ∈ (tree s).distinctQueries base then 1 else 0
  let fail (y : Q → A) (s : S) : ℝ := if bad y ((tree s).run y) then 1 else 0
  have mass (y) : expectation w (fail y) = eventMass w {s | bad y ((tree s).run y)} := by
    simp [expectation, fail, eventMass, mul_ite]
  have touch (v : Q) : 1 - δ₀ - δ v ≤ expectation w (hit v) := by
    have cover (s : S) : (1:ℝ) ≤ hit v s + fail base s + fail (x v) s := by
      rcases mem_distinctQueries_or_bad (tree s) base change bad v (separated v) with h | h | h
      · simp only [hit, h, ite_true, fail]
        split <;> split <;> norm_num
      · simp only [fail, h, ite_true, hit]
        split <;> split <;> norm_num
      · simp only [fail, x, h, ite_true, hit]
        split <;> split <;> norm_num
    have bound := expectation_mono law.nonneg cover
    rw [expectation_const_of_sum law.sum_eq_one, expectation_add, expectation_add, mass,
      mass] at bound
    linarith [changeErr v]
  calc
    _ ≤ ∑ v, expectation w (hit v) := Finset.sum_le_sum fun v _ => touch v
    _ = expectation w (fun s => ∑ v, hit v s) := (expectation_sum ..).symm
    _ = _ := by simp [hit]

open Classical in
private theorem cover_ennreal (t : QueryTree Q A O) (base change : Q → A)
    (bad : (Q → A) → O → Prop)
    (separated : ∀ v z, bad base z ∨ bad (Function.update base v (change v)) z) :
    (Fintype.card Q : ENNReal) ≤ (t.distinctQueries base).card +
      ((Fintype.card Q : ENNReal) * (if bad base (t.run base) then 1 else 0) +
        ∑ v, if bad (Function.update base v (change v))
          (t.run (Function.update base v (change v))) then 1 else 0) := by
  by_cases hb : bad base (t.run base)
  · simp only [hb, ite_true, mul_one]
    exact le_add_left (le_add_right le_rfl)
  · have := (Nat.cast_le (α := ENNReal)).mpr
      (card_le_card_distinctQueries_add_card_bad t base change bad separated hb)
    simp only [hb, ite_false, mul_zero, zero_add, Finset.sum_boole]
    simpa using this

open MeasureTheory in
/-- **Expected distinct queries, seeds drawn from a measure.** Only the two failure
events need be measurable. -/
theorem lintegral_card_distinctQueries_ge [MeasurableSpace S] (μ : Measure S)
    (tree : S → QueryTree Q A O) (base change : Q → A) (bad : (Q → A) → O → Prop)
    (separated : ∀ v z, bad base z ∨ bad (Function.update base v (change v)) z)
    (mbase : MeasurableSet {s | bad base ((tree s).run base)})
    (mchange : ∀ v, MeasurableSet {s | bad (Function.update base v (change v))
      ((tree s).run (Function.update base v (change v)))}) :
    (Fintype.card Q : ENNReal) * μ Set.univ ≤
      (∫⁻ s, (((tree s).distinctQueries base).card : ENNReal) ∂μ) +
        Fintype.card Q * μ {s | bad base ((tree s).run base)} +
        ∑ v, μ {s | bad (Function.update base v (change v))
          ((tree s).run (Function.update base v (change v)))} := by
  classical
  let Eb := {s | bad base ((tree s).run base)}
  let E (v : Q) := {s | bad (Function.update base v (change v))
    ((tree s).run (Function.update base v (change v)))}
  let g : S → ENNReal := fun s =>
    (Fintype.card Q : ENNReal) * Eb.indicator 1 s + ∑ v, (E v).indicator 1 s
  have cover (s : S) : (Fintype.card Q : ENNReal) ≤
      ((tree s).distinctQueries base).card + g s := by
    have := cover_ennreal (tree s) base change bad separated
    simpa [g, Eb, E, Set.indicator_apply] using this
  have mb : Measurable (Eb.indicator (1 : S → ENNReal)) := measurable_one.indicator mbase
  have me (v : Q) : Measurable ((E v).indicator (1 : S → ENNReal)) :=
    measurable_one.indicator (mchange v)
  have mg : Measurable g := (mb.const_mul _).add (Finset.measurable_sum _ fun v _ => me v)
  have hg : ∫⁻ s, g s ∂μ = Fintype.card Q * μ Eb + ∑ v, μ (E v) := by
    simp only [g]
    rw [lintegral_add_left (f := fun s => (Fintype.card Q : ENNReal) * Eb.indicator 1 s)
        (mb.const_mul _), lintegral_const_mul _ mb, lintegral_finsetSum _ fun v _ => me v,
      lintegral_indicator_one mbase]
    simp only [lintegral_indicator_one (mchange _), E, Eb]
  calc (Fintype.card Q : ENNReal) * μ Set.univ
      = ∫⁻ _s, (Fintype.card Q : ENNReal) ∂μ := by rw [lintegral_const, mul_comm]
    _ ≤ ∫⁻ s, (((tree s).distinctQueries base).card + g s) ∂μ := lintegral_mono cover
    _ = _ := by
      rw [lintegral_add_right _ mg, hg, ← add_assoc]

open Classical in
/-- **Expected distinct queries, seeds drawn from a `PMF`.** -/
theorem tsum_card_distinctQueries_ge (r : PMF S)
    (tree : S → QueryTree Q A O) (base change : Q → A) (bad : (Q → A) → O → Prop)
    (separated : ∀ v z, bad base z ∨ bad (Function.update base v (change v)) z) :
    (Fintype.card Q : ENNReal) ≤
      (∑' s, r s * ((tree s).distinctQueries base).card) +
        Fintype.card Q * r.toOuterMeasure {s | bad base ((tree s).run base)} +
        ∑ v, r.toOuterMeasure {s | bad (Function.update base v (change v))
          ((tree s).run (Function.update base v (change v)))} := by
  let Eb := {s | bad base ((tree s).run base)}
  let E (v : Q) := {s | bad (Function.update base v (change v))
    ((tree s).run (Function.update base v (change v)))}
  have cover (s : S) : (Fintype.card Q : ENNReal) ≤ ((tree s).distinctQueries base).card +
      ((Fintype.card Q : ENNReal) * Eb.indicator 1 s + ∑ v, (E v).indicator 1 s) := by
    have := cover_ennreal (tree s) base change bad separated
    simpa [Eb, E, Set.indicator_apply] using this
  have ind (F : Set S) (s : S) : r s * F.indicator 1 s = F.indicator r s := by
    by_cases h : s ∈ F <;> simp [h]
  calc (Fintype.card Q : ENNReal)
      = ∑' s, r s * Fintype.card Q := by rw [ENNReal.tsum_mul_right, r.tsum_coe, one_mul]
    _ ≤ ∑' s, r s * (((tree s).distinctQueries base).card +
        ((Fintype.card Q : ENNReal) * Eb.indicator 1 s + ∑ v, (E v).indicator 1 s)) :=
        tsum_le_tsum fun s => by gcongr; exact cover s
    _ = _ := by
      simp only [mul_add, Finset.mul_sum, mul_left_comm (r _), ind]
      rw [tsum_add, tsum_add,
        ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
        ← add_assoc]
      simp only [PMF.toOuterMeasure_apply, Eb, E]

end Distinct

end QueryTree

end RankingsWithoutFrequencies.Foundations.Sequence
