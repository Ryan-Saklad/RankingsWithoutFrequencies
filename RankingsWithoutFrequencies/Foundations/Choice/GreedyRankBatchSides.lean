module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchQuery
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchScreen

/-! # Observable conditional sides of a binary test -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

variable {w : X → I → Bool} {g : I → Bool} {E Y : Finset I} {W : Set (Finset X)}
    {t : ℕ} {A B : Finset X} {large : ↥Y → Bool → Prop}

/-- A pre-certified large side can be used even without evidence for a
member of the prescribed cell on it. -/
def available (w : X → I → Bool) (g : I → Bool) (E : Finset I)
    (large : ↥Y → Bool → Prop) (A : Finset X) (i : ↥Y) (b : Bool) : Prop :=
  large i b ∨ ∃ x ∈ A, passes w g E x ∧ w x i.1 = b

/-- Common answer or a coordinate with two available sides. -/
def answer (w : X → I → Bool) (g : I → Bool) (E : Finset I)
    (large : ↥Y → Bool → Prop) (A : Finset X) : ((↥Y → Bool) ⊕ ↥Y) → Prop
  | .inl y => ∀ x ∈ A, passes w g E x → code w Y x = y
  | .inr i => ∀ b, available w g E large A i b

/-- On each side not already certified large, a shorter conjunction
recognizes the target cell across all admissible populations. -/
def SideCover (w : X → I → Bool) (g : I → Bool) (E : Finset I)
    (large : ↥Y → Bool → Prop) (W : Set (Finset X)) (t : ℕ) : Prop :=
  ∀ i b, ∃ S : Finset I, S.card < t ∧
    (¬ large i b → ∀ A ∈ W, ∀ x ∈ A, w x i.1 = b → (passes w g S x ↔ passes w g E x))

/-- One reply including all fixed tests and coordinate i determines the
set of answers at i in the cell. -/
theorem match_in_cell {x : X} (hx : x ∈ A) (ok : passes w g E x) (i : I)
    (eq : reply w A (insert i E) = reply w B (insert i E)) :
    ∃ z ∈ B, passes w g E z ∧ w z i = w x i := by
  obtain ⟨z, hz, same⟩ := match_word eq hx
  exact ⟨z, hz, fun j hj => (same j (mem_insert_of_mem hj)).trans (ok j hj),
    same i (mem_insert_self _ _)⟩

/-- A family of coordinates needs at most two legal queries per
coordinate to determine all side-availability flags. -/
theorem SideCover.read (cover : SideCover w g E large W t) (R : Finset ↥Y) :
    ∃ Q : Finset (Finset I), Q.card ≤ 2*R.card ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ A ∈ W, ∀ B ∈ W, Agree w Q A B → ∀ i ∈ R, ∀ b,
        available w g E large A i b ↔ available w g E large B i b := by
  unfold SideCover at cover
  choose S size covers using cover
  let queries (i : ↥Y) := univ.image (fun b => insert i.1 (S i b))
  let Q := R.biUnion queries
  have bound (i : ↥Y) : (queries i).card ≤ 2 := card_image_le.trans_eq (by simp)
  refine ⟨Q, card_biUnion_le.trans ((sum_le_sum fun i _ => bound i).trans_eq ?_), ?_, ?_⟩
  · simp [Nat.mul_comm]
  · intro U hu
    obtain ⟨i, _, hit⟩ := mem_biUnion.mp hu
    obtain ⟨b, _, rfl⟩ := mem_image.mp hit
    exact (card_insert_le _ _).trans (size i b)
  intro A ha B hb eq i hi b
  have one (C D : Finset X) (hc : C ∈ W) (hd : D ∈ W) (same : Agree w Q C D) :
      available w g E large C i b → available w g E large D i b := by
    by_cases big : large i b
    · exact fun _ => Or.inl big
    intro h
    obtain ⟨x, hx, px, xb⟩ := h.resolve_left big
    have ok := (covers i b big C hc x hx xb).mpr px
    have asked : insert i.1 (S i b) ∈ Q :=
      mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_univ b)⟩
    obtain ⟨z, hz, pz, zx⟩ := match_in_cell hx ok i.1 (same _ asked)
    have zb := zx.trans xb
    exact Or.inr ⟨z, hz, (covers i b big D hd z hz zb).mp pz, zb⟩
  exact ⟨one A B ha hb eq, one B A hb ha (fun U hu => (eq U hu).symm)⟩

/-- A pair of distinct Booleans exhausts the two sides. -/
theorem both_sides {s z : Bool} (ne : s ≠ z) (b : Bool) : s = b ∨ z = b := by
  cases s <;> cases z <;> cases b <;> simp_all

end WeakBatch

end RankingsWithoutFrequencies.Foundations.Choice
