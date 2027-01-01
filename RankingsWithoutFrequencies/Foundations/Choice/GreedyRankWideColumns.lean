module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeCount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Populations assembled from prescribed disjoint classes

Choose one element of each class and include a fixed set of extra elements.
A test is variable in a class if two choices in the class disagree on it.
When each test is variable in at most one class, the total number of
variable tests over the classes is bounded by the batch size.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakBatch

open Finset RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

variable {X I J P : Type*} {w : X → I → Bool} {r : J → P → X}

/-- At most one class allows the outcome of any given test to vary. -/
def SingleVariable (w : X → I → Bool) (r : J → P → X) : Prop :=
  ∀ i j l p p' z z', w (r j p) i ≠ w (r j p') i →
    w (r l z) i ≠ w (r l z') i → j = l

/-- In the batch S, the tests that are variable within class j. -/
noncomputable def variableTests (w : X → I → Bool) (r : J → P → X)
    (S : Finset I) (j : J) : Finset I :=
  S.filter fun i => ∃ p p', w (r j p) i ≠ w (r j p') i

theorem variableTests_subset (w : X → I → Bool) (r : J → P → X) (S : Finset I) (j : J) :
    variableTests w r S j ⊆ S := filter_subset _ _

variable [Fintype J]

/-- The sets of variable tests are pairwise disjoint subsets of the batch. -/
theorem SingleVariable.card_variableTests (unique : SingleVariable w r) (S : Finset I) :
    ∑ j, (variableTests w r S j).card ≤ S.card := by
  have dis : (↑(univ : Finset J) : Set J).PairwiseDisjoint (variableTests w r S) := by
    intro j _ l _ diff
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨p,p',hp⟩ := (mem_filter.mp hi).2
    obtain ⟨z,z',hz⟩ := (mem_filter.mp hj).2
    exact diff (unique i j l p p' z z' hp hz)
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun j _ => filter_subset _ _)

variable [DecidableEq X]

/-- The support formed by choosing c j in class j and adjoining Z. -/
def choicePopulation (r : J → P → X) (Z : Finset X) (c : J → P) : Finset X :=
  Z ∪ univ.image fun j => r j (c j)

/-- Choices from disjoint classes give distinct populations of the stated size. -/
theorem choicePopulation_properties (r : J → P → X) (Z : Finset X)
    (separate : ∀ j l p z, r j p = r l z → j = l ∧ p = z)
    (outside : ∀ j p, r j p ∉ Z) :
    Function.Injective (choicePopulation r Z) ∧
      ∀ c, (choicePopulation r Z c).card = Fintype.card J + Z.card := by
  constructor
  · intro c d same
    funext j
    have mem : r j (c j) ∈ choicePopulation r Z d := by
      rw [← same]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    obtain ⟨l,_,eq⟩ := mem_image.mp ((mem_union.mp mem).resolve_left (outside j (c j)))
    obtain ⟨rfl,value⟩ := separate _ _ _ _ eq
    exact value.symm
  · intro c
    have dis : Disjoint Z (univ.image fun j => r j (c j)) := by
      apply disjoint_left.mpr
      intro x hx mem
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact outside _ _ hx
    have hi : Function.Injective (fun j => r j (c j)) := fun _ _ eq => (separate _ _ _ _ eq).1
    rw [choicePopulation, card_union_of_disjoint dis, card_image_of_injective _ hi, card_univ,
      add_comm]

/-- Equality on the variable tests of each class suffices for equality
of the set of joint answers on the entire batch. -/
theorem choicePopulation_reply (w : X → I → Bool) (r : J → P → X) (Z : Finset X)
    (S : Finset I) {c d : J → P}
    (agree : ∀ j, ∀ i ∈ variableTests w r S j, w (r j (c j)) i = w (r j (d j)) i) :
    reply w (choicePopulation r Z c) S = reply w (choicePopulation r Z d) S := by
  have same (j : J) (i : I) (hi : i ∈ S) : w (r j (c j)) i = w (r j (d j)) i := by
    by_contra bad
    exact bad (agree j i (mem_filter.mpr ⟨hi,c j,d j,bad⟩))
  have step (a b : J → P)
      (h : ∀ j, ∀ i ∈ S, w (r j (a j)) i = w (r j (b j)) i) :
      reply w (choicePopulation r Z a) S ⊆ reply w (choicePopulation r Z b) S := by
    rintro f ⟨x,hx,fit⟩
    rcases mem_union.mp hx with fixed | vary
    · exact ⟨x,mem_union_left _ fixed,fit⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp vary
    refine ⟨r j (b j),mem_union_right _ (mem_image_of_mem _ hj),fun i hi => ?_⟩
    exact (h j i hi).symm.trans (fit i hi)
  exact Set.Subset.antisymm (step c d same) (step d c fun j i hi => (same j i hi).symm)

/-- On any prescribed product family with at most one variable class per
test, any query tree has at most 2^(qt) successful inputs. -/
theorem SingleVariable.count_choice [Fintype P] [DecidableEq J]
    (unique : SingleVariable w r) (Z : Finset X)
    (inj : Function.Injective (choicePopulation r Z)) (t q : ℕ)
    (T : QueryTree (Finset I) (Set (I → Bool)) (Finset X))
    (paths : ∀ c, T.depth (reply w (choicePopulation r Z c)) ≤ q ∧
      ∀ S ∈ T.queries (reply w (choicePopulation r Z c)), S.card ≤ t) :
    ((univ.image (choicePopulation r Z)).filter fun A => T.run (reply w A) = A).card ≤
      2^(q*t) := by
  let row (c : J → P) (j : J) := r j (c j)
  have bit (i : I) : ∃ f : (J → P) → Bool, ∀ c d, f c = f d →
      ∀ j, w (row c j) i = w (row d j) i := by
    by_cases h : ∃ j p p', w (r j p) i ≠ w (r j p') i
    · obtain ⟨l,p,z,hl⟩ := h
      refine ⟨fun c => w (row c l) i,fun c d eq j => ?_⟩
      by_contra different
      exact different ((unique i l j p z (c j) (d j) hl different) ▸ eq)
    · push Not at h
      exact ⟨fun _ => false,fun c d _ j => h j (c j) (d j)⟩
  choose f stable using bit
  have encode (S : Finset I) : ∃ u : (J → P) → (↥S → Bool), ∀ c d, u c = u d →
      reply w (choicePopulation r Z c) S = reply w (choicePopulation r Z d) S := by
    refine ⟨fun c i => f i c, fun c d eq => choicePopulation_reply w r Z S ?_⟩
    intro j i hi
    exact stable i c d (congrFun eq ⟨i,variableTests_subset w r S j hi⟩) j
  have count := count_success _ inj encode t q T paths
  convert count using 3
  ext
  simp only [mem_image]

end RankingsWithoutFrequencies.Foundations.Choice.WeakBatch
