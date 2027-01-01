module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakInsertionStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthEncoding
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTreeLemmas

@[expose] public section

/-! # One step of the insertion algorithm for weak ranking queries

Restricting a permutation to a set of names gives a comparison word.
Consecutive comparisons on those names test membership in the restricted
support. After inserting a new name, the old word and the new name's
position determine the extended word.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset WeakBatch RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

variable {V : Type*} [LinearOrder V]

/-- A restricted order has a membership test of width at most the
number of names minus one, using only pairs of distinct names. -/
theorem restricted_test (S : Finset V) (r : Equiv.Perm V) :
    ∃ T : Finset (V × V), T ⊆ S ×ˢ S ∧ T.card ≤ S.card-1 ∧ (∀ p ∈ T, p.1 ≠ p.2) ∧
      ∀ q, passes rankComparisonBit (rankComparisonBit r) T q →
        code rankComparisonBit (S ×ˢ S) q = code rankComparisonBit (S ×ˢ S) r := by
  choose P ord using fun q : Equiv.Perm V => RankTag.exists_reranking
    (fun i : ↥S => q i.1) (fun _ _ h => Subtype.ext (q.injective h))
  obtain ⟨R,len,ne,unique⟩ := greedyRankConsecutive (P r)
  let liftPair := fun p : ↥S × ↥S => (p.1.1,p.2.1)
  have key (q : Equiv.Perm V) (p : ↥S × ↥S) :
      rankComparisonBit (P q) p = rankComparisonBit q (liftPair p) := by
    exact decide_eq_decide.mpr (ord _ _ _)
  refine ⟨R.image liftPair,?_,card_image_le.trans (by simpa using len),?_,?_⟩
  · intro p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨u.1.2,u.2.2⟩
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact fun h => ne u hu (Subtype.ext h)
  · intro q hit
    have eq : P q = P r := unique _ fun p hp =>
      (key q p).trans ((hit _ (mem_image_of_mem _ hp)).trans (key r p).symm)
    funext p
    obtain ⟨⟨x,y⟩,hp⟩ := p
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    let u : ↥S × ↥S := (⟨x,hx⟩,⟨y,hy⟩)
    exact (key q u).symm.trans ((congrArg (fun f => rankComparisonBit f u) eq).trans (key r u))

/-- Equal restricted orders with the same insertion position have equal
extended orders. The lower sections are nested in the common old order. -/
theorem insertion_determines (S : Finset V) (x : V) {r q : Equiv.Perm V}
    (old : code rankComparisonBit (S ×ˢ S) r = code rankComparisonBit (S ×ˢ S) q)
    (pos : (S.filter fun a => r a ≤ r x).card = (S.filter fun a => q a ≤ q x).card) :
    code rankComparisonBit (insert x S ×ˢ insert x S) r =
      code rankComparisonBit (insert x S ×ˢ insert x S) q := by
  have cmp (a b : V) (ha : a ∈ S) (hb : b ∈ S) : r a ≤ r b ↔ q a ≤ q b :=
    decide_eq_decide.mp (congrFun old ⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩)
  let R := S.filter fun a => r a ≤ r x
  let Q := S.filter fun a => q a ≤ q x
  have eq : R = Q := by
    by_cases sub : R ⊆ Q
    · exact eq_of_subset_of_card_le sub pos.ge
    refine (eq_of_subset_of_card_le ?_ pos.le).symm
    obtain ⟨a,ha,na⟩ := not_subset.mp sub
    obtain ⟨ha,la⟩ := mem_filter.mp ha
    have lt : q x < q a := lt_of_not_ge fun h => na (mem_filter.mpr ⟨ha,h⟩)
    intro b hb
    obtain ⟨hb,lb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,le_trans ((cmp b a hb ha).mpr (lb.trans lt.le)) la⟩
  have cross (a : V) (ha : a ∈ S) : r a ≤ r x ↔ q a ≤ q x := by
    simpa [R,Q,ha] using (show a ∈ R ↔ a ∈ Q by rw [eq])
  funext p
  obtain ⟨⟨a,b⟩,hp⟩ := p
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  apply decide_eq_decide.mpr
  change r a ≤ r b ↔ q a ≤ q b
  change a ∈ insert x S at ha
  change b ∈ insert x S at hb
  rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
  · simp [ha,hb]
  · rw [ha]
    by_cases e : b = x
    · simp [e]
    simpa [not_le, lt_iff_le_and_ne, Ne.symm e] using not_congr (cross b hb)
  · rw [hb]
    exact cross a ha
  · exact cmp a b ha hb

/-- A list of old words yields at most one new word for each old word
and insertion position. -/
theorem insertion_count (S : Finset V) (x : V) (W : Finset (↥(S ×ˢ S) → Bool))
    (D : Finset (↥(insert x S ×ˢ insert x S) → Bool)) (f : (↥(insert x S ×ˢ insert x S) → Bool) →
      Equiv.Perm V) (old : ∀ v ∈ D, code rankComparisonBit (S ×ˢ S) (f v) ∈ W)
    (word : ∀ v ∈ D, code rankComparisonBit (insert x S ×ˢ insert x S) (f v) = v) :
    D.card ≤ W.card * (S.card+1) := by
  let F := fun v => (code rankComparisonBit (S ×ˢ S) (f v),
    (S.filter fun a => f v a ≤ f v x).card)
  rw [← card_range (S.card+1), ← card_product]
  refine card_le_card_of_injOn F ?_ ?_
  · intro v hv
    exact mem_product.mpr ⟨old v hv,mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))⟩
  · intro v hv u hu e
    exact (word v hv).symm.trans ((insertion_determines S x
      (congrArg Prod.fst e) (congrArg Prod.snd e)).trans (word u hu))

/-- Given any upper list of old words, test every possible extension
by one membership query. The extension stage never asks a self-comparison. -/
theorem insertion_step [Fintype V] (S : Finset V) (x : V)
    (W : Finset (↥(S ×ˢ S) → Bool)) :
    let L := insert x S ×ˢ insert x S
    ∃ T : QueryTree (Finset (V × V)) (Set (V × V → Bool)) (Finset (↥L → Bool)),
      (∀ r, T.depth r ≤ W.card * (S.card+1) ∧
        ∀ E ∈ T.queries r, E.card ≤ (insert x S).card-1 ∧ ∀ p ∈ E, p.1 ≠ p.2) ∧
      ∀ A : Finset (Equiv.Perm V), profiles rankComparisonBit (S ×ˢ S) A ⊆ W →
        T.run (reply rankComparisonBit A) = profiles rankComparisonBit L A := by
  intro L
  let P := univ.filter fun r : Equiv.Perm V => code rankComparisonBit (S ×ˢ S) r ∈ W
  let D := P.image (code rankComparisonBit L)
  have existsRep (v) (hv : v ∈ D) : ∃ r ∈ P, code rankComparisonBit L r = v :=
    mem_image.mp hv
  choose! f old word using existsRep
  have size : D.card ≤ W.card * (S.card+1) :=
    insertion_count S x W D f (fun v hv => (mem_filter.mp (old v hv)).2) word
  choose test sub width ne isolate using fun v => restricted_test (insert x S) (f v)
  let Q := D.image test
  let finish := fun r : Finset (V × V) → Set (V × V → Bool) =>
    D.filter fun v => rankComparisonBit (f v) ∈ r (test v)
  refine ⟨QueryTree.readThen Q.toList (fun _ => ∅) finish,?_,?_⟩
  · intro r
    rw [QueryTree.depth_readThen,QueryTree.queries_readThen,length_toList]
    refine ⟨card_image_le.trans size,?_⟩
    intro E hE
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_toList.mp hE)
    exact ⟨width v,ne v⟩
  · intro A cover
    have localAnswer (r s : Finset (V × V) → Set (V × V → Bool))
        (eq : ∀ E ∈ Q.toList, r E = s E) : finish r = finish s := by
      apply filter_congr
      intro v hv
      rw [eq _ (mem_toList.mpr (mem_image_of_mem _ hv))]
    rw [QueryTree.run_readThen _ _ _ _ localAnswer]
    ext v
    constructor
    · intro hv
      obtain ⟨hv,q,hq,hit⟩ := mem_filter.mp hv
      exact mem_image.mpr ⟨q,hq,(isolate v q hit).trans (word v hv)⟩
    · intro hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      have cand : q ∈ P := mem_filter.mpr ⟨mem_univ _,cover (mem_image_of_mem _ hq)⟩
      have hd := mem_image_of_mem (code rankComparisonBit L) cand
      refine mem_filter.mpr ⟨hd,q,hq,?_⟩
      intro i hi
      exact congrFun (word _ hd).symm ⟨i,sub _ hi⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
