import Definitions.Def_LatticeAttack_Research_Wall1_SlackHigherRankError
import Definitions.Def_LatticeAttack_Research_Wall1_RawDistinctInputMoments

set_option autoImplicit true

/-! An exact rank spectrum for the outstanding compatible deficient mass. -/
noncomputable section
namespace SigabaNeo.Wall1.AffineGraphMoments
open Finset
open scoped Classical
variable {q m n h : ℕ} [Fact q.Prime]

def compatibleRankCount {α : Type*} (S : Finset α) (z : α → Fin h → Point m n q)
    (r : ℕ) : ℕ :=
  (S.filter fun e ↦ (inputRows (z e)).rank = r ∧
    ∀ i, outputRows (z e) i ∈ LinearMap.range (inputRows (z e)).mulVecLin).card

lemma deficient_rankWeight_spectrum (z : Fin h → Point m n q) :
    (if (inputRows z).rank < h then rankWeight z else 0) =
      ∑ r ∈ range h, if (inputRows z).rank = r ∧
        (∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin)
        then 1/(q : ℝ)^(r*m) else 0 := by
  by_cases hc : ∀ i, outputRows z i ∈ LinearMap.range (inputRows z).mulVecLin
  · simp only [hc, rankWeight]
    simp [mem_range]
  · simp only [rankWeight, hc, ite_false, and_false, sum_const_zero, ite_self]

theorem compatible_deficient_mass_eq_spectrum {α : Type*} (S : Finset α)
    (z : α → Fin h → Point m n q) :
    (∑ e ∈ S.filter (fun e ↦ (inputRows (z e)).rank < h), rankWeight (z e)) =
      ∑ r ∈ range h, (compatibleRankCount S z r : ℝ)/(q : ℝ)^(r*m) := by
  rw [sum_filter]
  simp_rw [deficient_rankWeight_spectrum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [← sum_filter, sum_const, nsmul_eq_mul, compatibleRankCount]
  ring

end SigabaNeo.Wall1.AffineGraphMoments
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset RawPrefixOccupancy CenteredPrefixOccupancy AffineGraphMoments
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

abbrev slackDistinctInputTuples (h : ℕ) :=
  (univ : Finset (OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)).filter
    (fun e ↦ Function.Injective (fun i ↦ (e i).val.2))

theorem slackCompatibleDeficientMass_eq_distinct (h : ℕ) :
    slackCompatibleDeficientMass h =
      ∑ e ∈ (slackDistinctInputTuples h).filter
        (fun e ↦ (inputRows (fun i ↦ rawAffinePoint (e i).val)).rank < h),
          rankWeight (fun i ↦ rawAffinePoint (e i).val) := by
  symm
  apply sum_subset
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
  · intro e he hn
    apply raw_rankWeight_zero_of_not_injective (centeredBall 119 slackRadius)
      (fun z hz ↦ ((mem_centeredBall slackRadius z).mp hz).1) e
    intro hi
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, (mem_filter.mp he).2⟩)

def slackCompatibleRankCount (h r : ℕ) : ℕ :=
  compatibleRankCount (slackDistinctInputTuples h) (fun e i ↦ rawAffinePoint (e i).val) r

theorem slackCompatibleDeficientMass_eq_spectrum (h : ℕ) :
    slackCompatibleDeficientMass h =
      ∑ r ∈ range h, (slackCompatibleRankCount h r : ℝ)/(3329 : ℝ)^(r*400) := by
  rw [slackCompatibleDeficientMass_eq_distinct]
  simpa only [slackCompatibleRankCount, Nat.cast_ofNat] using
    compatible_deficient_mass_eq_spectrum (slackDistinctInputTuples h)
      (fun e i ↦ rawAffinePoint (e i).val)

lemma slackDistinctInputTuples_rank_ge_two (h : ℕ) (hh : 2 ≤ h)
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : e ∈ slackDistinctInputTuples h) :
    2 ≤ (inputRows (fun i ↦ rawAffinePoint (e i).val)).rank := by
  let a : Fin h := ⟨0, by omega⟩
  let b : Fin h := ⟨1, by omega⟩
  apply inputRows_rank_ge_two _ a b
  intro hr
  have hin : (e a).val.2 = (e b).val.2 := centered_reduce_injective _ _
    (((mem_centeredBall slackRadius (e a).val).mp (e a).property).2.1)
    (((mem_centeredBall slackRadius (e b).val).mp (e b).property).2.1) hr
  have hab := (mem_filter.mp he).2 hin
  have hv := congrArg Fin.val hab
  change 0 = 1 at hv
  omega

lemma slackCompatibleRankCount_low (h r : ℕ) (hh : 2 ≤ h) (hr : r < 2) :
    slackCompatibleRankCount h r = 0 := by
  unfold slackCompatibleRankCount compatibleRankCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, heq, _⟩ := mem_filter.mp he
  have hlo := slackDistinctInputTuples_rank_ge_two h hh e he
  change (inputRows (fun i ↦ rawAffinePoint (e i).val)).rank = r at heq
  rw [heq] at hlo
  omega

theorem slackCompatibleDeficientMass_eq_nontrivial_spectrum (h : ℕ) (hh : 2 ≤ h) :
    slackCompatibleDeficientMass h =
      ∑ r ∈ (range h).filter (fun r ↦ 2 ≤ r),
        (slackCompatibleRankCount h r : ℝ)/(3329 : ℝ)^(r*400) := by
  rw [slackCompatibleDeficientMass_eq_spectrum]
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr hn
  have hlo : r < 2 := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨hr, he⟩)
  rw [slackCompatibleRankCount_low h r hh hlo]
  simp

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackCompatibleDeficientMass_eq_spectrum
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.slackCompatibleDeficientMass_eq_nontrivial_spectrum
