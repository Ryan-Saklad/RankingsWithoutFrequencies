module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakInsertionStep
public import Mathlib.Data.Finset.Preimage

@[expose] public section

/-! # Iterating insertion without a population size parameter

Use the insertion method of Mao and Wu, *Learning Mixtures of Permutations*.
The width bound holds on every branch. On a true branch, the number of
distinct restrictions is at most the size of the unknown population.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
private theorem trivial_profiles (S : Finset V) (hs : S.card ≤ 1)
    (A : Finset (Equiv.Perm V)) (ha : A.Nonempty) :
    {code rankComparisonBit (S ×ˢ S) (Equiv.refl V)} =
      profiles rankComparisonBit (S ×ˢ S) A := by
  unfold profiles
  refine (image_const ha _).symm.trans (image_congr ?_)
  intro r _
  funext p
  obtain ⟨⟨a,b⟩,hp⟩ := p
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have e : a = b := card_le_one.mp hs a ha b hb
  simp [WeakBatch.code,rankComparisonBit,e]

/-- One tree recovers the support on any prescribed set of names.
After the first name, extending j names costs at most j+1 queries per
distinct old restriction. -/
theorem WeakJoin.insertion_profiles (S : Finset V) :
    ∃ T : QueryTree (Finset (V × V)) (Set (V × V → Bool)) (Finset (↥(S ×ˢ S) → Bool)),
      (∀ r, ∀ E ∈ T.queries r, E.card ≤ S.card-1 ∧ ∀ p ∈ E, p.1 ≠ p.2) ∧
      ∀ A : Finset (Equiv.Perm V), A.Nonempty →
        T.run (reply rankComparisonBit A) = profiles rankComparisonBit (S ×ˢ S) A ∧
        T.depth (reply rankComparisonBit A) ≤ A.card * ((S.card+1).choose 2-1) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨.done _,by simp,fun A ha => ⟨trivial_profiles ∅ (by simp) A ha,Nat.zero_le _⟩⟩
  | @insert x S hx ih =>
    by_cases first : S = ∅
    · exact ⟨.done _,by simp,fun A ha =>
        ⟨trivial_profiles (insert x S) (by simp [first]) A ha,Nat.zero_le _⟩⟩
    obtain ⟨T,width,ok⟩ := ih
    choose F fit good using insertion_step S x
    refine ⟨T.bind F,?_,?_⟩
    · intro r E hE
      rw [QueryTree.queries_bind] at hE
      rcases List.mem_append.mp hE with h | h
      · obtain ⟨len,ne⟩ := width r E h
        rw [card_insert_of_notMem hx]
        exact ⟨by omega,ne⟩
      exact (fit _ r).2 _ h
    · intro A ha
      obtain ⟨run,cost⟩ := ok A ha
      rw [QueryTree.run_bind, QueryTree.depth_bind, run]
      refine ⟨good _ A (Subset.refl _),?_⟩
      have words : (profiles rankComparisonBit (S ×ˢ S) A).card ≤ A.card := card_image_le
      refine (Nat.add_le_add cost ((fit _ _).1.trans (Nat.mul_le_mul_right _ words))).trans_eq ?_
      rw [← Nat.left_distrib,card_insert_of_notMem hx,Nat.choose_succ_succ' (S.card+1) 1,
        Nat.choose_one_right]
      have hs : 0 < S.card := card_pos.mpr (ne_empty_iff_nonempty.mp first)
      have pos : 0 < (S.card+1).choose 2 := Nat.choose_pos (by omega)
      congr 1
      norm_num only
      omega

/-- The insertion strategy recovers the full population, with no
cardinality promise and with comparisons only between distinct names. -/
theorem greedyRankWeakInsertion : GreedyRankWeakInsertion V := by
  let S := (univ : Finset V)
  let w := code rankComparisonBit (S ×ˢ S)
  have inj : Function.Injective w := by
    intro r q e
    apply rankComparisonBit_injective
    funext p
    exact congrFun e ⟨p,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  obtain ⟨T,width,ok⟩ := insertion_profiles S
  refine ⟨T.map (fun C => C.preimage w inj.injOn),?_,?_⟩
  · intro r
    rw [QueryTree.queries_map]
    simpa only [S,card_univ] using width r
  · intro A ha
    obtain ⟨run,cost⟩ := ok A ha
    rw [QueryTree.run_map,QueryTree.depth_map,run]
    refine ⟨?_,by simpa only [S,card_univ] using cost⟩
    ext q
    rw [mem_preimage]
    exact ⟨fun h => by
      obtain ⟨r,hr,e⟩ := mem_image.mp h
      exact inj e ▸ hr, fun h => mem_image_of_mem _ h⟩

end RankingsWithoutFrequencies.Foundations.Choice
