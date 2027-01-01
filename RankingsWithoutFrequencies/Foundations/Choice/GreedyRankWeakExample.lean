module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExamplePatterns
import Mathlib.Tactic

@[expose] public section

/-! # A missing-bit construction for support-only winner reports

One block is the tag and t further blocks record the ordinary bits. Both
populations contain both tags for each word with a single ordinary bit set.
The populations differ on their tag for the all-zero ordinary word. Any t
menus miss a block, so the sole exceptional answer can always be imitated.
-/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankPanel.Cube RankBlocks
open scoped Classical

namespace WeakTag

variable {I : Type*} [LinearOrder I] {t : ℕ} (e : Fin (t+1) ↪ I)

private def base (b : Bool) (i : I) : Bool := if i = e 0 then b else false

private def point (x : Bool × Fin t) (i : I) : Bool :=
  if i = e 0 then x.1 else decide (i = e x.2.succ)

private def extra (b : Bool) : Ballot I := promote (base e b)

variable [Fintype I]

private def core : Finset (Ballot I) := univ.image (fun x => promote (point e x))

private theorem prom_inj : Function.Injective (promote : (I → Bool) → Ballot I) := by
  intro x y h
  simpa only [RankPairParity.recover] using congrArg answers h

private theorem size : (core e).card = 2*t := by
  have inj : Function.Injective (fun x => promote (point e x)) := by
    intro x y h
    have equal := prom_inj h
    apply Prod.ext
    · simpa [point] using congrFun equal (e 0)
    · simpa [point] using congrFun equal (e x.2.succ)
  rw [core,card_image_of_injective _ inj]
  simp

private theorem outside (b) : extra e b ∉ core e := by
  intro mem
  obtain ⟨x,_,same⟩ := mem_image.mp mem
  have eq := congrFun (prom_inj same) (e x.2.succ)
  simp [point,base] at eq

private theorem distinct : extra e false ≠ extra e true := by
  intro h
  have eq := congrFun (prom_inj h) (e 0)
  simp [base] at eq

private theorem imitate (b c : Bool) (S : Finset I) (small : S.card ≤ t) :
    ∃ y : I → Bool, promote y ∈ insert (extra e c) (core e) ∧
      ∀ i ∈ S, y i = base e b i := by
  obtain ⟨j,missing⟩ : ∃ j, e j ∉ S := by
    by_contra! cover
    have sub : univ.image e ⊆ S := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact cover j
    have bound := card_le_card sub
    rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin] at bound
    omega
  cases j using Fin.cases with
  | zero =>
    refine ⟨base e c,mem_insert_self _ _,fun i hi => ?_⟩
    have ne : i ≠ e 0 := fun h => missing (h ▸ hi)
    simp [base,ne]
  | succ j =>
    refine ⟨point e (b,j),mem_insert_of_mem (mem_image.mpr ⟨(b,j),mem_univ _,rfl⟩),
      fun i hi => ?_⟩
    have ne : i ≠ e j.succ := fun h => missing (h ▸ hi)
    simp [point,base,ne]

private theorem reports {C : Finset (Ballot I)} (sub : core e ⊆ C) :
    SameRankMenuPatterns t (insert (extra e false) C) (insert (extra e true) C) := by
  intro S small f
  choose block keep using (winner_depends_on_one_block (A := I) (L := Bool))
  have step (b c : Bool)
      (h : ∃ r ∈ insert (extra e b) C, ∀ i ∈ S, rankMenuChoice r i = f i) :
      ∃ r ∈ insert (extra e c) C, ∀ i ∈ S, rankMenuChoice r i = f i := by
    obtain ⟨r,hr,fit⟩ := h
    rcases mem_insert.mp hr with rfl|mem
    · obtain ⟨y,hy,agree⟩ := imitate e b c (S.image block) (card_image_le.trans small)
      refine ⟨promote y, insert_subset_insert _ sub hy, fun i hi => ?_⟩
      exact (keep i y (base e b) (agree _ (mem_image_of_mem block hi))).trans (fit i hi)
    · exact ⟨r,mem_insert_of_mem mem,fit⟩
  exact ⟨step false true,step true false⟩

private theorem realize {C : Finset (Ballot I)} (sub : core e ⊆ C)
    (avoid : ∀ b, extra e b ∉ C) :
    ∃ A B : Finset (Ballot I), A.card = C.card+1 ∧ B.card = C.card+1 ∧
      (A ∩ B).card = C.card ∧ A ≠ B ∧ SameRankMenuPatterns t A B ∧ SameRankPatterns t A B := by
  have same := reports e sub
  refine ⟨_,_,card_insert_of_notMem (avoid false),card_insert_of_notMem (avoid true),
    ?_,?_,same,same.comparisons⟩
  · suffices h : insert (extra e false) C ∩ insert (extra e true) C = C by rw [h]
    ext r
    simp only [mem_inter,mem_insert]
    grind [distinct]
  · intro h
    have mem : extra e false ∈ insert (extra e true) C := by rw [← h]; exact mem_insert_self _ _
    exact (mem_insert.mp mem).elim (distinct e) (avoid false)

end WeakTag

open WeakTag

theorem greedyRankWeakExample : GreedyRankWeakExample := by
  intro t
  let e := Function.Embedding.refl (Fin (t+1))
  have h := realize e (Subset.refl _) (outside e)
  rw [size] at h
  exact h

theorem greedyRankWeakExamplePadded {I : Type*} [Fintype I] [LinearOrder I] :
    GreedyRankWeakExamplePadded I := by
  intro t k hI large room
  obtain ⟨e⟩ : Nonempty (Fin (t+1) ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let U := (univ.erase (extra e false)).erase (extra e true)
  have contained : core e ⊆ U := by
    intro r hr
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · exact fun h => outside e true (h ▸ hr)
    · exact fun h => outside e false (h ▸ hr)
  have cap : k-1 ≤ U.card := by
    have mem : extra e true ∈ univ.erase (extra e false) :=
      mem_erase.mpr ⟨(distinct e).symm,mem_univ _⟩
    unfold U
    rw [card_erase_of_mem mem,card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨C,sub,inside,sz⟩ := exists_subsuperset_card_eq contained
    (show (core e).card ≤ k-1 by rw [size]; omega) cap
  have avoid : ∀ b, extra e b ∉ C := by
    intro b mem
    have h := inside mem
    cases b
    · exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
    · exact (mem_erase.mp h).1 rfl
  obtain ⟨A,B,ha,hb,inter,rest⟩ := realize e sub avoid
  exact ⟨A,B,by omega,by omega,by omega,rest⟩

end RankingsWithoutFrequencies.Foundations.Choice

end
