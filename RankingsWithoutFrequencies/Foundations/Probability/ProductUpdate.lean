module

public import RankingsWithoutFrequencies.Foundations.Probability.Bernoulli
public import RankingsWithoutFrequencies.Foundations.Probability.Product

@[expose] public section

/-! # Resampling a coordinate in a product law -/

namespace RankingsWithoutFrequencies.Foundations.Probability

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

/-- To compute the mass of an event, one may first draw one coordinate separately and
then overwrite that coordinate of an independent draw. Only the row resampled has to sum to one. -/
theorem eventMass_tensor_update_row (p : (i : I) → V i → ℝ) (i : I) (q : V i → ℝ)
    (one : ∑ a, p i a = 1)
    (s : Set (∀ i, V i)) :
    eventMass (tensor (Function.update p i q)) s =
      ∑ a, q a * eventMass (tensor p) {v | Function.update v i a ∈ s} := by
  classical
  conv_lhs => rw [← one_mul (eventMass _ _), ← one, Finset.sum_mul]
  simp only [eventMass_def, Set.mem_ofPred_eq, Finset.mul_sum, ← Fintype.sum_prod_type']
  let swap : (V i × (∀ i, V i)) → (V i × (∀ i, V i)) :=
    fun z => (z.2 i, Function.update z.2 i z.1)
  have flip : Function.Involutive swap := by rintro ⟨a, v⟩; simp [swap]
  refine Fintype.sum_equiv flip.toPerm _ _ ?_
  rintro ⟨a, v⟩
  change p i a * (if v ∈ s then tensor (Function.update p i q) v else 0) =
    q (v i) * (if Function.update (Function.update v i a) i (v i) ∈ s then
      tensor p (Function.update v i a) else 0)
  have rest : ∏ j ∈ Finset.univ.erase i, p j (Function.update v i a j) =
      ∏ j ∈ Finset.univ.erase i, p j (v j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have others : ∏ j ∈ Finset.univ.erase i, Function.update p i q j (v j) =
      ∏ j ∈ Finset.univ.erase i, p j (v j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_idem, Function.update_eq_self, tensor,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), rest, others, Function.update_self]
  split <;> simp [mul_left_comm]

/-- Condition on one coordinate of a product. -/
theorem eventMass_tensor_update (p : (i : I) → V i → ℝ) (i : I) (one : ∑ a, p i a = 1)
    (s : Set (∀ i, V i)) :
    eventMass (tensor p) s =
      ∑ a, p i a * eventMass (tensor p) {v | Function.update v i a ∈ s} := by
  simpa only [Function.update_eq_self] using eventMass_tensor_update_row p i (p i) one s

/-- The probability of an event of independent bits is affine in any one success probability.
The two coefficients are computed with the remaining probabilities unchanged. -/
theorem eventMass_bernoulli_update (d : I → ℝ) (i : I) (t : ℝ) (s : Set (I → Bool)) :
    eventMass (tensor fun j => bernoulliVec (Function.update d i t j)) s =
      t * eventMass (tensor fun j => bernoulliVec (d j)) {m | Function.update m i true ∈ s} +
      (1 - t) * eventMass (tensor fun j => bernoulliVec (d j))
        {m | Function.update m i false ∈ s} := by
  have rows : (fun j => bernoulliVec (Function.update d i t j)) =
      Function.update (fun j => bernoulliVec (d j)) i (bernoulliVec t) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [rows, eventMass_tensor_update_row _ _ _ (by simp [bernoulliVec]), Fintype.sum_bool]
  rfl

/-- The probability that every bit from a finite set is true. -/
theorem eventMass_bernoulli_all_true {d : I → ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (S : Finset I) :
    eventMass (tensor fun i => bernoulliVec (d i)) {m | ∀ i ∈ S, m i = true} = ∏ i ∈ S, d i := by
  let C (i : I) : Set Bool := if i ∈ S then {true} else Set.univ
  have set : {m : I → Bool | ∀ i ∈ S, m i = true} = {m | ∀ i, m i ∈ C i} := by
    ext m
    simp only [Set.mem_ofPred_eq, C]
    exact forall_congr' fun i => by by_cases h : i ∈ S <;> simp [h]
  rw [set, eventMass_tensor_pi]
  have one (i : I) : eventMass (bernoulliVec (d i)) (C i) = if i ∈ S then d i else 1 := by
    by_cases h : i ∈ S
    · simp [C, h, eventMass_def, bernoulliVec]
    · rw [show C i = Set.univ by simp [C, h], eventMass_univ,
        (isProbVec_bernoulliVec (hd i).1 (hd i).2).sum_eq_one, ite_eq_right h]
  simp only [one, Finset.prod_ite_mem, Finset.univ_inter]

end RankingsWithoutFrequencies.Foundations.Probability
