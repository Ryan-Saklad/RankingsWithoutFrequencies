module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchPack
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchWitness

/-! # Reading all paired block supports inside one cell -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {P : X → Prop} {A B : Finset X}
    {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ}

/-- The chosen blocks need only cover the tests. Overlap is harmless. -/
structure Blocks (L : Finset I) (D : Fin 7 → Finset I) (t : ℕ) : Prop where
  inside : ∀ j, D j ⊆ L
  size : ∀ j, (D j).card ≤ (3*t+6)/7
  full : ∀ i ∈ L, ∃ j, i ∈ D j

theorem make_blocks (hL : L.card ≤ 3*t) : ∃ D, Blocks L D t := by
  obtain ⟨D, fit, cover⟩ := blocks (m := 7) (a := (3*t+6)/7) L (by omega)
  exact ⟨D, fun j => (fit j).1, fun j => (fit j).2, cover⟩

/-- Members satisfying a path predicate. -/
noncomputable def cell (P : X → Prop) (A : Finset X) : Finset X :=
  A.filter P

/-- Membership in P is determined by the coordinates E. -/
def LocalCell (w : X → I → Bool) (P : X → Prop) (E : Finset I) : Prop :=
  ∀ x y, P x → (∀ i ∈ E, w y i = w x i) → P y

/-- A fixed answer to one binary test. -/
noncomputable def side (w : X → I → Bool) (i : I) (b : Bool)
    (A : Finset X) : Finset X := A.filter fun x => w x i = b

/-- Members giving a fixed word on a block. -/
noncomputable def fibre (w : X → I → Bool) (U : Finset I) (p : ↥U → Bool)
    (A : Finset X) : Finset X := A.filter fun x => code w U x = p

/-- Sum of block-support sizes. A large score certifies many individuals. -/
noncomputable def score (w : X → I → Bool) (D : Fin 7 → Finset I)
    (A : Finset X) : ℕ := ∑ j, (profiles w (D j) A).card

theorem score_bound : score w D A ≤ 7*A.card := by
  have h : ∑ j, (profiles w (D j) A).card ≤ ∑ _ : Fin 7, A.card :=
    sum_le_sum fun _ _ => card_image_le
  simpa [score] using h

theorem score_mono (sub : A ⊆ B) : score w D A ≤ score w D B :=
  sum_le_sum fun _ _ => card_le_card (image_mono _ sub)

theorem side_eq (w : X → I → Bool) (P : X → Prop) (i : I) (b : Bool) (A : Finset X) :
    side w i b (cell P A) = cell (fun x => P x ∧ w x i = b) A := by
  ext
  simp [cell, side, and_assoc]

theorem side_card (w : X → I → Bool) (i : I) (A : Finset X) :
    (side w i false A).card + (side w i true A).card = A.card := by
  simpa [side] using card_filter_add_card_filter_not (s := A) (fun x => w x i = false)

theorem side_union (w : X → I → Bool) (i : I) (A : Finset X) :
    side w i false A ∪ side w i true A = A := by
  ext x
  cases h : w x i <;> simp [side, h]

theorem LocalCell.branch (h : LocalCell w P E) (i : I) (b : Bool) :
    LocalCell w (fun x => P x ∧ w x i = b) (insert i E) :=
  fun x y hx eq => ⟨h x y hx.1 fun j hj => eq j (mem_insert_of_mem hj),
    (eq i (mem_insert_self _ _)).trans hx.2⟩

/-- For each pair of blocks, every observed joint pattern in A also
occurs in B. Different pairs may have different witnesses. -/
def Paired (w : X → I → Bool) (D : Fin 7 → Finset I) (A B : Finset X) : Prop :=
  ∀ j k, ∀ x ∈ A, ∃ y ∈ B,
    code w (D j) y = code w (D j) x ∧ code w (D k) y = code w (D k) x

/-- The path conditions can be shared by both blocks of a single query. -/
noncomputable def pairQueries (D : Fin 7 → Finset I) (E : Finset I) :
    Finset (Finset I) := univ.image fun z : Fin 7 × Fin 7 => E ∪ D z.1 ∪ D z.2

theorem pairs_fit (h : Blocks L D t) (ht : 512 ≤ t) (depth : E.card ≤ 28) :
    (pairQueries D E).card ≤ 49 ∧ ∀ S ∈ pairQueries D E, S.card ≤ t := by
  refine ⟨card_image_le.trans_eq (by simp), ?_⟩
  intro S hs
  obtain ⟨⟨j, k⟩, _, rfl⟩ := mem_image.mp hs
  change (E ∪ D j ∪ D k).card ≤ t
  have hj := h.size j
  have hk := h.size k
  exact (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))

theorem pairs_seen (loc : LocalCell w P E) (eq : Agree w (pairQueries D E) A B) :
    Paired w D (cell P A) (cell P B) := by
  intro j k x hx
  obtain ⟨ha, px⟩ := mem_filter.mp hx
  have ans : reply w A (E ∪ D j ∪ D k) = reply w B (E ∪ D j ∪ D k) :=
    eq _ (mem_image_of_mem _ (mem_univ (j, k)))
  obtain ⟨y, hy, same⟩ := match_word ans ha
  exact ⟨y, mem_filter.mpr ⟨hy, loc _ _ px fun i hi =>
    same _ (mem_union_left _ (mem_union_left _ hi))⟩,
    funext fun i => same i.1 (mem_union_left _ (mem_union_right _ i.2)),
    funext fun i => same i.1 (mem_union_right _ i.2)⟩

theorem Paired.score_side (pairs : Paired w D A B) {i : I} (h : Blocks L D t)
    (hi : i ∈ L) (b : Bool) :
    score w D (side w i b A) ≤ score w D (side w i b B) := by
  obtain ⟨j, hj⟩ := h.full i hi
  refine sum_le_sum fun k _ => card_le_card ?_
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  obtain ⟨ha, xb⟩ := mem_filter.mp hx
  obtain ⟨y, hy, left, right⟩ := pairs j k x ha
  exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, (congrFun left ⟨i, hj⟩).trans xb⟩, right⟩

theorem Paired.project (pairs : Paired w D A B) (j k : Fin 7)
    {x : X} (hx : x ∈ A) :
    code w (D k) x ∈ profiles w (D k) (fibre w (D j) (code w (D j) x) B) := by
  obtain ⟨y, hy, left, right⟩ := pairs j k x hx
  exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, left⟩, right⟩

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
