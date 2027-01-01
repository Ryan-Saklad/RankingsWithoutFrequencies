module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthEncoding
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBoundaryFlip
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Indistinguishable populations on just t+2 names

Use the two parity classes, the zero word with its neighbours, and
two words differing only in a tag bit. The last pair can be padded by
arbitrary other rankings outside the embedding.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace RankWidth

variable {t : ℕ}

private theorem missed {S : Finset (Fin (t+1))} (hs : S.card ≤ t) : ∃ i, i ∉ S := by
  obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin (t+1))).card by simpa using hs)
  exact ⟨i,out⟩

open RankBoundary RankPairParity RankPanel.Cube

/-- A free bit changes the parity of a word while preserving every answer
in the query. Both parity classes have exactly half the words. -/
theorem parity (t : ℕ) :
    ∃ A B : Finset (Fin (t+1) → Bool),
      A.card = 2^t ∧ B.card = 2^t ∧ Disjoint A B ∧ A ≠ B ∧ SameWeakPatterns id t A B := by
  let A := univ.filter fun x : Fin (t+1) → Bool => 0 < signs univ x
  have live (x : Fin (t+1) → Bool) : signs univ x ≠ 0 := by
    intro zero
    have h := signs_sq univ x
    simp [zero] at h
  have size : A.card = 2^t := by
    have h := product_flip.card_positive live
    rw [Fintype.card_fin,pow_succ] at h
    unfold A
    omega
  have rest : Aᶜ.card = 2^t := by
    have h := card_add_card_compl A
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ] at h
    omega
  have ne : A ≠ Aᶜ := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [size]; exact pow_pos (by decide) _)
    exact fun eq => mem_compl.mp (eq ▸ hx : x ∈ Aᶜ) hx
  refine ⟨A,Aᶜ,size,rest,disjoint_compl_right,ne,?_⟩
  intro S hs f
  obtain ⟨i,out⟩ := missed hs
  have keep (x : Fin (t+1) → Bool) (fit : ∀ j ∈ S, x j = f j) :
      ∀ j ∈ S, toggle i x j = f j :=
    fun j hj => (toggle_ne (show j ≠ i from fun h => out (h ▸ hj)) x).trans (fit j hj)
  constructor
  · rintro ⟨x,hx,fit⟩
    refine ⟨toggle i x,mem_compl.mpr ?_,keep x fit⟩
    intro h
    have neg := (mem_filter.mp h).2
    rw [product_flip i x] at neg
    exact (neg_pos.mp neg).not_ge (mem_filter.mp hx).2.le
  · rintro ⟨x,hx,fit⟩
    refine ⟨toggle i x,mem_filter.mpr ⟨mem_univ _,?_⟩,keep x fit⟩
    rw [product_flip i x]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp fun h =>
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (live x))

/-- Adding the zero word to the t+1 unit words preserves all projections
on at most t coordinates. -/
theorem nested (t : ℕ) :
    ∃ A B : Finset (Fin (t+1) → Bool),
      A.card = t+1 ∧ B.card = t+2 ∧ A ⊂ B ∧ SameWeakPatterns id t A B := by
  let one (j i : Fin (t+1)) := decide (i = j)
  let zero : Fin (t+1) → Bool := fun _ => false
  let A := univ.image one
  have inj : Function.Injective one := by
    intro i j h
    simpa [one] using congrFun h i
  have size : A.card = t+1 := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have out : zero ∉ A := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have b := congrFun e i
    simp [one,zero] at b
  refine ⟨A,insert zero A,size,by rw [card_insert_of_notMem out,size],ssubset_insert out,?_⟩
  intro S hs f
  constructor
  · rintro ⟨x,hx,fit⟩
    exact ⟨x,mem_insert_of_mem hx,fit⟩
  · rintro ⟨x,hx,fit⟩
    rcases mem_insert.mp hx with rfl | ha
    · obtain ⟨j,miss⟩ := missed hs
      refine ⟨one j,mem_image_of_mem one (mem_univ _),fun i hi => ?_⟩
      have ne : i ≠ j := fun h => miss (h ▸ hi)
      rw [← fit i hi]
      simp [one,zero,ne]
    · exact ⟨x,ha,fit⟩

/-- With one tag and t data bits, place both tagged copies of each unit
data word in the common part. Either tag for zero data gives the same
projections at width t. -/
theorem centres (t : ℕ) :
    ∃ (D : Finset (Fin (t+1) → Bool)) (x y : Fin (t+1) → Bool),
      D.card = 2*t ∧ x ∉ D ∧ y ∉ D ∧ x ≠ y ∧
      SameWeakPatterns id t (insert x D) (insert y D) := by
  let base (b : Bool) (i : Fin (t+1)) := if i = 0 then b else false
  let point (z : Bool × Fin t) (i : Fin (t+1)) := if i = 0 then z.1 else decide (i = z.2.succ)
  let D := univ.image point
  have inj : Function.Injective point := by
    intro z z' eq
    apply Prod.ext
    · simpa [point] using congrFun eq 0
    · simpa [point] using congrFun eq z.2.succ
  have size : D.card = 2*t := by
    unfold D
    rw [card_image_of_injective _ inj]
    simp
  have out (b) : base b ∉ D := by
    intro h
    obtain ⟨z,_,eq⟩ := mem_image.mp h
    have e := congrFun eq z.2.succ
    simp [point,base] at e
  have ne : base false ≠ base true := by
    intro h
    have e := congrFun h 0
    simp [base] at e
  refine ⟨D,base false,base true,size,out _,out _,ne,?_⟩
  intro S hs f
  obtain ⟨j,miss⟩ := missed hs
  have step (b c : Bool)
      (h : ∃ x ∈ insert (base b) D, ∀ i ∈ S, x i = f i) :
      ∃ x ∈ insert (base c) D, ∀ i ∈ S, x i = f i := by
    obtain ⟨x,hx,fit⟩ := h
    rcases mem_insert.mp hx with rfl | hD
    · cases j using Fin.cases with
      | zero =>
        refine ⟨base c,mem_insert_self _ _,fun i hi => ?_⟩
        have ne : i ≠ 0 := fun h => miss (h ▸ hi)
        rw [← fit i hi]
        simp [base,ne]
      | succ j =>
        refine ⟨point (b,j),mem_insert_of_mem (mem_image_of_mem point (mem_univ _)),
          fun i hi => ?_⟩
        have ne : i ≠ j.succ := fun h => miss (h ▸ hi)
        rw [← fit i hi]
        simp [base,point,ne]
    · exact ⟨x,mem_insert_of_mem hD,fit⟩
  exact ⟨step false true,step true false⟩

end RankWidth

variable {X I V : Type*} [Fintype V] [LinearOrder V]

/-- Adding an identical set of new objects on both sides preserves
equality of the replies. The new set need not be disjoint. -/
theorem SameWeakPatterns.union_right [DecidableEq X] {w : X → I → Bool} {t : ℕ}
    {A B : Finset X} (same : SameWeakPatterns w t A B) (D : Finset X) :
    SameWeakPatterns w t (A ∪ D) (B ∪ D) := by
  intro S hs f
  have expand (C : Finset X) :
      (∃ x ∈ C ∪ D, ∀ i ∈ S, w x i = f i) ↔
      (∃ x ∈ C, ∀ i ∈ S, w x i = f i) ∨ (∃ x ∈ D, ∀ i ∈ S, w x i = f i) := by
    simp only [mem_union, or_and_right, exists_or]
  rw [expand A,expand B,same S hs f]

/-- A single replacement collision can be enlarged to every size less
than the universe by filling out the common part. -/
theorem SameWeakPatterns.pad_replacement [Fintype X] [DecidableEq X]
    {w : X → I → Bool} {t k : ℕ} {D : Finset X} {x y : X}
    (same : SameWeakPatterns w t (insert x D) (insert y D)) (hx : x ∉ D)
    (hy : y ∉ D) (ne : x ≠ y) (large : D.card < k) (room : k < Fintype.card X) :
    ∃ A B : Finset X,
      A.card = k ∧ B.card = k ∧ (A ∩ B).card + 1 = k ∧ A ≠ B ∧ SameWeakPatterns w t A B := by
  let U := (univ.erase x).erase y
  have sub : D ⊆ U := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => hy (e ▸ hz),mem_erase.mpr ⟨fun e => hx (e ▸ hz),mem_univ _⟩⟩
  have cap : k-1 ≤ U.card := by
    have mem : y ∈ univ.erase x := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    unfold U
    rw [card_erase_of_mem mem,card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨C,inside,res,sz⟩ := exists_subsuperset_card_eq sub (show D.card ≤ k-1 by omega) cap
  have a : x ∉ C := fun h => (mem_erase.mp (mem_erase.mp (res h)).2).1 rfl
  have b : y ∉ C := fun h => (mem_erase.mp (res h)).1 rfl
  have inter : insert x C ∩ insert y C = C := by
    ext z
    simp only [mem_inter,mem_insert]
    exact ⟨fun ⟨p,q⟩ => p.elim (fun e => q.resolve_left (fun d => ne (e.symm.trans d))) id,
      fun h => ⟨.inr h,.inr h⟩⟩
  refine ⟨insert x C,insert y C,?_,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem a]; omega
  · rw [card_insert_of_notMem b]; omega
  · rw [inter]; omega
  · intro h
    have m : x ∈ insert y C := h ▸ mem_insert_self x C
    exact a ((mem_insert.mp m).resolve_left ne)
  · simpa only [insert_union, union_eq_right.mpr inside] using same.union_right C

/-- All three extremal examples use at most t+2 names before padding. -/
theorem greedyRankFiniteWidthExamples : GreedyRankFiniteWidthExamples V := by
  intro t room
  obtain ⟨e,trans⟩ := greedyRankFiniteWidthEncoding (V := V)
    (id : (Fin (t+1) → Bool) → Fin (t+1) → Bool) Function.injective_id
    (by rw [Fintype.card_fin]; omega)
  refine ⟨?_,?_,?_⟩
  · intro k large bound
    obtain ⟨D,x,y,size,hx,hy,ne,h⟩ := RankWidth.centres t
    have same := (trans t _ _).mpr h
    rw [map_insert,map_insert] at same
    exact SameWeakPatterns.pad_replacement same (by simpa using hx) (by simpa using hy)
      (e.injective.ne ne) (by rw [card_map,size]; omega) (by rwa [Fintype.card_perm])
  · obtain ⟨A,B,a,b,d,ne,h⟩ := RankWidth.parity t
    exact ⟨A.map e,B.map e,by rwa [card_map],by rwa [card_map],(disjoint_map e).mpr d,
      (map_injective e).ne ne,(trans t _ _).mpr h⟩
  · obtain ⟨A,B,a,b,s,h⟩ := RankWidth.nested t
    exact ⟨A.map e,B.map e,by rwa [card_map],by rwa [card_map],map_ssubset_map.mpr s,
      (trans t _ _).mpr h⟩

end RankingsWithoutFrequencies.Foundations.Choice
