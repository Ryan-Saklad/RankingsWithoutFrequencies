module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyEvents
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes
import Mathlib.Tactic

@[expose] public section

/-! # Joint winner reports identify extreme ranking laws -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [LinearOrder V]

@[simp] theorem simultaneousRankWinners_empty :
    simultaneousRankWinners (∅ : Set (RankMenu V × V)) = Set.univ := by
  ext r
  simp [simultaneousRankWinners]

@[simp] theorem simultaneousRankWinners_singleton (S : RankMenu V) (i : V) :
    simultaneousRankWinners {(S,i)} = {r | rankMenuChoice r S = i} := by
  ext r
  simp [simultaneousRankWinners]

theorem simultaneousRankWinners_union (a b : Set (RankMenu V × V)) :
    simultaneousRankWinners (a ∪ b) = simultaneousRankWinners a ∩ simultaneousRankWinners b := by
  ext r
  simp [simultaneousRankWinners, or_imp, forall_and]

variable [Fintype V] {p q : Equiv.Perm V → ℝ} {k : ℕ}

/-- The order-one reports recover the ordinary menu table. -/
theorem SameRankReports.single (h : SameRankReports k p q) (hk : 1 ≤ k) :
    rankMenuMass p = rankMenuMass q := by
  funext S i
  simpa [rankMenuMass] using h {(S,i)} (by simpa using hk)

/-- In the additional slot after the first 2k menus, it suffices to observe a
two-name comparison. All reports concern answers on one common ranking. -/
theorem greedyRankIdentify_of_pairs
    (he : p ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ)
    (hq : IsProbVec q) (matchBase : SameRankReports (2*k) p q)
    (matchPairs : ∀ a : Finset (RankMenu V × V), a.card ≤ 2*k →
      ∀ i j : V, i ≠ j → ∀ v : V,
        eventMass p (simultaneousRankWinners ↑a ∩ {r | rankMenuChoice r (rankPairMenu i j) = v}) =
          eventMass q (simultaneousRankWinners ↑a ∩ {r | rankMenuChoice r (rankPairMenu i j) = v})) :
    p = q := by
  let E : Set (Set (Equiv.Perm V)) :=
    {A | ∃ a : Finset (RankMenu V × V), a.card ≤ k ∧ A = simultaneousRankWinners ↑a}
  let D : Set (Set (Equiv.Perm V)) :=
    {S | S = Set.univ ∨ ∃ i j : V, i ≠ j ∧ ∃ v, S = {r | rankMenuChoice r (rankPairMenu i j) = v}}
  have whole : Set.univ ∈ E := ⟨∅, by simp, by simp⟩
  have sep (x y : Equiv.Perm V) (ne : x ≠ y) : ∃ S ∈ D, x ∉ S ∧ y ∈ S := by
    obtain ⟨i,j,hij,diff⟩ : ∃ i j, i ≠ j ∧
        rankMenuChoice x (rankPairMenu i j) ≠ rankMenuChoice y (rankPairMenu i j) := by
      by_contra! same
      exact ne (rank_eq_of_pair_observations x y same)
    let v := rankMenuChoice y (rankPairMenu i j)
    exact ⟨{r | rankMenuChoice r (rankPairMenu i j) = v},
      Or.inr ⟨i,j,hij,v,rfl⟩, diff, rfl⟩
  have table : {w | IsProbVec w ∧ ∀ A ∈ E, eventMass p A = eventMass w A} =
      {w | IsProbVec w ∧ SameRankReports k p w} := by
    ext w
    constructor
    · exact fun h => ⟨h.1, fun a ha => h.2 _ ⟨a,ha,rfl⟩⟩
    · rintro ⟨hw,fit⟩
      refine ⟨hw, ?_⟩
      rintro _ ⟨a,ha,rfl⟩
      exact fit a ha
  apply finiteEventIdentification E D whole (Or.inl rfl) sep p q (by rwa [table]) hq
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ S (rfl | ⟨i,j,hij,v,rfl⟩)
  · have card : (a ∪ b).card ≤ 2*k := (card_union_le a b).trans (by omega)
    simpa [simultaneousRankWinners_union] using matchBase (a ∪ b) card
  · have card : (a ∪ b).card ≤ 2*k := (card_union_le a b).trans (by omega)
    simpa [simultaneousRankWinners_union] using matchPairs (a ∪ b) card i j hij v

/-- Reports through order 2k+1 identify a law extreme for the order-k reports. -/
theorem greedyRankIdentify : GreedyRankIdentify V := by
  intro k p q he hq reports
  apply greedyRankIdentify_of_pairs he hq (fun a ha => reports a (by omega))
  intro a ha i j _ v
  have card : (a ∪ {(rankPairMenu i j,v)}).card ≤ 2*k+1 :=
    (card_union_le _ _).trans (by simpa using ha)
  simpa only [coe_union, coe_singleton, simultaneousRankWinners_union,
    simultaneousRankWinners_singleton] using reports (a ∪ {(rankPairMenu i j,v)}) card

/-- Third-order identification for the extreme fits to separate menu shares. -/
theorem greedyRankIdentifyThird : GreedyRankIdentifyThird V := by
  intro p q he hq reports
  apply greedyRankIdentify 1 p q _ hq reports
  exact ⟨⟨he.1.1, fun _ _ => rfl⟩, fun _ ha _ hb line =>
    he.2 ⟨ha.1, (ha.2.single le_rfl).symm⟩ ⟨hb.1, (hb.2.single le_rfl).symm⟩ line⟩

end RankingsWithoutFrequencies.Foundations.Choice
