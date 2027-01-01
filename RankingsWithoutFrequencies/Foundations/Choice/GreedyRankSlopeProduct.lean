module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeCount

/-! # Recovering independent choices from disjoint classes

Choose one member of each class. If every binary test is constant within
all but one class, the reply to t tests costs at most t bits to encode.
Fixed members outside the classes can fill the support to a prescribed size.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakBatch

open Finset RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

variable {X I J P : Type*} [Fintype X] [Fintype J] [Fintype P]

/-- A product family for support recovery. Even a tree that is allowed
errors succeeds on at most 2^(qt) members, for any batch width t. -/
theorem product_population (w : X → I → Bool) (r : J → P → X)
    (separate : ∀ j l p z, r j p = r l z → j = l ∧ p = z)
    (unique : ∀ i j l p p' z z', w (r j p) i ≠ w (r j p') i →
      w (r l z) i ≠ w (r l z') i → j = l)
    {k : ℕ} (base : Fintype.card J ≤ k)
    (room : Fintype.card J = k ∨ Fintype.card J * Fintype.card P + (k - Fintype.card J)
      ≤ Fintype.card X) :
    ∃ H : Finset (Finset X), H.card = Fintype.card P ^ Fintype.card J ∧
      (∀ A ∈ H, A.card = k) ∧
      ∀ (t q : ℕ) (T : QueryTree (Finset I) (Set (I → Bool)) (Finset X)),
        (∀ A ∈ H, T.depth (reply w A) ≤ q ∧ ∀ S ∈ T.queries (reply w A), S.card ≤ t) →
        (H.filter fun A => T.run (reply w A) = A).card ≤ 2^(q*t) := by
  let pool := univ.image (fun a : J × P => r a.1 a.2)
  have spare : k - Fintype.card J ≤ poolᶜ.card := by
    rcases room with exactSize | enough
    · omega
    · have count : pool.card ≤ Fintype.card J * Fintype.card P :=
        card_image_le.trans (by rw [card_univ,Fintype.card_prod])
      rw [card_compl]
      omega
  obtain ⟨D,free,sd⟩ := exists_subset_card_eq spare
  have outside (j : J) (p : P) : r j p ∉ D :=
    fun hd => (mem_compl.mp (free hd)) (mem_image.mpr ⟨(j,p),mem_univ _,rfl⟩)
  let row (c : J → P) (j : J) := r j (c j)
  let pop (c : J → P) := D ∪ univ.image (row c)
  have member (c : J → P) (j : J) : row c j ∈ pop c :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have inj : Function.Injective pop := by
    intro c d h
    funext j
    have mem : row c j ∈ pop d := h ▸ member c j
    obtain ⟨l,_,eq⟩ := mem_image.mp ((mem_union.mp mem).resolve_left (outside j (c j)))
    obtain ⟨rfl,value⟩ := separate _ _ _ _ eq
    exact value.symm
  have size (c : J → P) : (pop c).card = k := by
    have dis : Disjoint D (univ.image (row c)) := by
      apply disjoint_left.mpr
      intro x hx mem
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact outside _ _ hx
    have hi : Function.Injective (row c) := fun _ _ eq => (separate _ _ _ _ eq).1
    unfold pop
    rw [card_union_of_disjoint dis,card_image_of_injective _ hi,card_univ,sd]
    omega
  have bit (i : I) : ∃ f : (J → P) → Bool, ∀ c d, f c = f d →
      ∀ j, w (row c j) i = w (row d j) i := by
    by_cases h : ∃ j p p', w (r j p) i ≠ w (r j p') i
    · obtain ⟨l,p,z,hl⟩ := h
      refine ⟨fun c => w (row c l) i,fun c d eq j => ?_⟩
      by_contra different
      exact different ((unique i l j p z (c j) (d j) hl different) ▸ eq)
    · push Not at h
      exact ⟨fun _ => false,fun c d _ j => h j (c j) (d j)⟩
  refine ⟨univ.image pop,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun]
  · intro A ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    exact size c
  · intro t q T paths
    exact count_success pop inj (column_code row D bit) t q T
      (fun c => paths _ (mem_image_of_mem pop (mem_univ c)))

end RankingsWithoutFrequencies.Foundations.Choice.WeakBatch
