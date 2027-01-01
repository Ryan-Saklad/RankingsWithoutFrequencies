module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankTaggedKeys
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeak
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-! # Top-or-bottom insertion and consecutive comparisons

Give the names indices starting at zero. Place each subsequent name
above or below the entire current order according to one binary test.
This uses just one more name than tests. Conversely, consecutive
comparisons isolate any given ranking on the full space of permutations.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

variable {X I V : Type*} [Fintype V] [LinearOrder V]

/-- A comparison on the encoded rankings reads at most the test attached
to the larger name index. Comparing to name zero reads that test exactly. -/
theorem greedyRankFiniteWidthEncoding [Fintype I] : GreedyRankFiniteWidthEncoding V X I := by
  intro w sep room
  let o := Fintype.orderIsoFinOfCardEq V rfl
  let idx (a : V) := (o.symm a).val
  let pos (i : I) := ((Fintype.equivFin I) i).val + 1
  have hi : Function.Injective idx := fun _ _ h => o.symm.injective (Fin.ext h)
  have hp : Function.Injective pos := fun _ _ h =>
    (Fintype.equivFin I).injective (Fin.ext (Nat.succ.inj h))
  let up (x : X) (a : V) := ∃ i, pos i = idx a ∧ w x i = true
  let key (x : X) (a : V) : ℤ := if up x a then idx a else -(idx a : ℤ)
  have inj (x : X) : Function.Injective (key x) := by
    intro a b h
    apply hi
    unfold key at h
    split_ifs at h <;> omega
  choose E order using fun x => RankTag.exists_reranking (key x) (inj x)
  let zero := o ⟨0, by omega⟩
  let label (i : I) := o ⟨pos i, by
    have := ((Fintype.equivFin I) i).isLt
    unfold pos
    omega⟩
  have read (x : X) (i : I) : rankComparisonBit (E x) (zero, label i) = w x i := by
    have z : idx zero = 0 := by simp [idx, zero]
    have l : idx (label i) = pos i := by simp [idx, label]
    have nz : 0 < pos i := Nat.succ_pos _
    have u : up x (label i) ↔ w x i = true := by
      unfold up
      rw [l]
      exact ⟨fun ⟨j,h,b⟩ => hp h ▸ b, fun b => ⟨i,rfl,b⟩⟩
    have orig : key x zero = 0 := by simp [key, z]
    have val : key x (label i) = (if w x i then (pos i : ℤ) else -(pos i : ℤ)) := by
      simp only [key,u,l]
    apply Bool.eq_iff_iff.mpr
    simp only [rankComparisonBit, decide_eq_true_eq, order, orig, val]
    cases w x i <;> simp
  have emb : Function.Injective E := by
    intro x y eq
    apply sep
    funext i
    rw [← read x, ← read y, eq]
  let e : X ↪ Equiv.Perm V := ⟨E, emb⟩
  let dep (p : V × V) := univ.filter fun i => pos i = max (idx p.1) (idx p.2)
  have one (p : V × V) : (dep p).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun _ ha _ hb => hp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have keep (p : V × V) (x y : X) (agree : ∀ i ∈ dep p, w x i = w y i) :
      rankComparisonBit (E x) p = rankComparisonBit (E y) p := by
    have same (a : V) (h : idx a = max (idx p.1) (idx p.2)) : up x a ↔ up y a := by
      have b (i : I) (hi : pos i = idx a) : w x i = w y i :=
        agree i (mem_filter.mpr ⟨mem_univ _,hi.trans h⟩)
      exact ⟨fun ⟨i,hi,hx⟩ => ⟨i,hi,(b i hi).symm.trans hx⟩,
        fun ⟨i,hi,hy⟩ => ⟨i,hi,(b i hi).trans hy⟩⟩
    rw [rankComparisonBit,rankComparisonBit,decide_eq_decide,order,order]
    rcases lt_trichotomy (idx p.1) (idx p.2) with lt|eq|gt
    · have u := same p.2 (max_eq_right lt.le).symm
      unfold key
      simp only [u]
      split_ifs <;> omega
    · rw [hi eq]
      simp
    · have u := same p.1 (max_eq_left gt.le).symm
      unfold key
      simp only [u]
      split_ifs <;> omega
  refine ⟨e,fun t A B => ?_⟩
  constructor
  · intro h S hs f
    let q (i : I) := (zero, label i)
    have step {A B : Finset X} (h : SameWeakPatterns rankComparisonBit t (A.map e) (B.map e))
        (a : ∃ x ∈ A, ∀ i ∈ S, w x i = f i) : ∃ x ∈ B, ∀ i ∈ S, w x i = f i := by
      obtain ⟨x,hx,hf⟩ := a
      obtain ⟨r,hr,agree⟩ := (h (S.image q) (card_image_le.trans hs)
        (rankComparisonBit (e x))).mp ⟨e x,mem_map.mpr ⟨x,hx,rfl⟩,fun _ _ => rfl⟩
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hr
      refine ⟨y,hy,fun i hi => ?_⟩
      rw [← hf i hi, ← read y i, ← read x i]
      exact agree _ (mem_image_of_mem q hi)
    exact ⟨step h,step (SameWeakPatterns.symm h)⟩
  · intro h S hs f
    have size : (S.biUnion dep).card ≤ t := by
      have b := card_biUnion_le_card_mul S dep 1 (fun p _ => one p)
      exact b.trans (by simpa only [mul_one] using hs)
    have step {A B : Finset X} (h : SameWeakPatterns w t A B)
        (a : ∃ r ∈ A.map e, ∀ p ∈ S, rankComparisonBit r p = f p) :
        ∃ r ∈ B.map e, ∀ p ∈ S, rankComparisonBit r p = f p := by
      obtain ⟨r,hr,fit⟩ := a
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hr
      obtain ⟨y,hy,agree⟩ := (h _ size (w x)).mp ⟨x,hx,fun _ _ => rfl⟩
      refine ⟨e y,mem_map.mpr ⟨y,hy,rfl⟩,fun p hp => ?_⟩
      exact (keep p y x fun i hi => agree i (mem_biUnion.mpr ⟨p,hp,hi⟩)).trans (fit p hp)
    exact ⟨step h,step h.symm⟩

/-- In a ranking sorted from worst to best, a competing permutation that
preserves every consecutive comparison is strictly increasing in that order. -/
theorem greedyRankConsecutive : GreedyRankConsecutive V := by
  intro r
  cases h : Fintype.card V with
  | zero =>
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h
    refine ⟨∅,by simp,by simp,fun q _ => ?_⟩
    exact Equiv.ext fun i => isEmptyElim i
  | succ n =>
    let o := Fintype.orderIsoFinOfCardEq V h
    let name := o.toEquiv.trans r.symm
    let pair (i : Fin n) := (name i.castSucc, name i.succ)
    have lt (i : Fin n) : i.castSucc < i.succ := by simp
    have ne (i : Fin n) : name i.castSucc ≠ name i.succ := name.injective.ne (lt i).ne
    refine ⟨univ.image pair,card_image_le.trans (by simp),?_,?_⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact ne i
    · intro q agree
      have inc : StrictMono (fun i => o.symm (q (name i))) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        apply o.symm.strictMono
        refine lt_of_le_of_ne ?_ (q.injective.ne (ne i))
        have same := agree _ (mem_image_of_mem pair (mem_univ i))
        have orig : r (name i.castSucc) ≤ r (name i.succ) := by
          simpa [name] using (o.strictMono (lt i)).le
        exact (decide_eq_true_eq.mp (same.trans (decide_eq_true orig)))
      apply Equiv.ext
      intro a
      obtain ⟨i,rfl⟩ := name.surjective a
      have eq := congrArg o (show o.symm (q (name i)) = i from inc.apply_eq)
      simpa [name] using eq

/-- At width n−1, the replies identify every finite population, including
the empty population. -/
theorem SameRankPatterns.eq_of_card_le {A B : Finset (Equiv.Perm V)} {t : ℕ}
    (same : SameRankPatterns t A B) (ht : Fintype.card V - 1 ≤ t) : A = B := by
  have sub {A B : Finset (Equiv.Perm V)} (h : SameRankPatterns t A B) : A ⊆ B := by
    intro r hr
    obtain ⟨S,size,_,unique⟩ := greedyRankConsecutive r
    obtain ⟨q,hq,fit⟩ := (h S (size.trans ht) (rankComparisonBit r)).mp
      ⟨r,hr,fun _ _ => rfl⟩
    exact unique q fit ▸ hq
  exact Subset.antisymm (sub same) (sub (SameWeakPatterns.symm same))

end RankingsWithoutFrequencies.Foundations.Choice
