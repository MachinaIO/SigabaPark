import Definitions.Def_LatticeAttack_Research_Wall1_ExactSupportReconstruction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Inverse

set_option autoImplicit true

/-! Mobius cancellation over labels absent from a tuple of joint defects. -/
noncomputable section
namespace SigabaNeo.Wall1.MissingLabelCancellation
open Finset PowerSeries
variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Every optional label contributes a difference from one. -/
theorem signed_subset_product (S : Finset ι) (f : ι → R) :
    (∑ A ∈ S.powerset, (-1 : R) ^ (S.card - A.card) * ∏ i ∈ A, f i) =
      ∏ i ∈ S, (f i - 1) := by
  rw [show (fun i ↦ f i - 1) = (fun i ↦ f i + (-1)) by funext i; ring,
    prod_add]
  apply sum_congr rfl
  intro A hA
  rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hA)]
  ring

/-- U contains mandatory labels; S contains exactly the missing labels. -/
theorem mandatory_optional_product (U S : Finset ι) (hUS : Disjoint U S) (f : ι → R) :
    (∑ A ∈ S.powerset, (-1 : R) ^ (S.card - A.card) * ∏ i ∈ U ∪ A, f i) =
      (∏ i ∈ U, f i) * ∏ i ∈ S, (f i - 1) := by
  rw [← signed_subset_product, mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [prod_union (hUS.mono_right (mem_powerset.mp hA))]
  ring

/-- The optional-label identity is exactly Mobius support extraction with mandatory labels. -/
theorem exactSupport_forced_product (U S : Finset ι) (hUS : Disjoint U S) (f : ι → ℝ) :
    ExactSupportReconstruction.exactSupport
      (fun A ↦ if U ⊆ A then ∏ i ∈ A, f i else 0) (U ∪ S) =
      (∏ i ∈ U, f i) * ∏ i ∈ S, (f i - 1) := by
  classical
  rw [ExactSupportReconstruction.exactSupport_disjoint_union _ U S hUS]
  rw [sum_eq_single U]
  · simpa using mandatory_optional_product U S hUS f
  · intro A hA hne
    apply sum_eq_zero
    intro B hB
    have hnot : ¬ U ⊆ A ∪ B := by
      intro hsub
      have hUA : U ⊆ A := by
        intro i hi
        rcases mem_union.mp (hsub hi) with hia | hib
        · exact hia
        · exact False.elim ((disjoint_left.mp hUS) hi ((mem_powerset.mp hB) hib))
      exact hne (Subset.antisymm (mem_powerset.mp hA) hUA)
    simp [hnot]
  · simp

/-- With normalized factors, every missing label raises the minimum degree by one. -/
theorem missing_product_divisible (S : Finset ι) (F : ι → PowerSeries R)
    (hF : ∀ i ∈ S, constantCoeff (F i) = 1) :
    (X : PowerSeries R) ^ S.card ∣ ∏ i ∈ S, (F i - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, pow_succ, prod_insert ha]
    have hd : (X : PowerSeries R) ∣ F a - 1 := by
      rw [X_dvd_iff]
      simp [hF a (mem_insert_self a S)]
    have ht := ih (fun i hi ↦ hF i (mem_insert_of_mem hi))
    simpa [mul_comm] using mul_dvd_mul hd ht

theorem missing_product_coeff_zero (S : Finset ι) (F : ι → PowerSeries R)
    (hF : ∀ i ∈ S, constantCoeff (F i) = 1) (n : ℕ) (hn : n < S.card) :
    coeff n (∏ i ∈ S, (F i - 1)) = 0 :=
  (X_pow_dvd_iff.mp (missing_product_divisible S F hF)) n hn

/-- Normalized inverse powers are the factors arising in the formal logarithm expansion. -/
theorem inverse_power_missing_coeff_zero (S : Finset ι) (F : ι → PowerSeries ℝ)
    (hF : ∀ i ∈ S, constantCoeff (F i) = 1) (r n : ℕ) (hn : n < S.card) :
    coeff n (∏ i ∈ S, ((F i)⁻¹ ^ r - 1)) = 0 := by
  apply missing_product_coeff_zero S (fun i ↦ (F i)⁻¹ ^ r) _ n hn
  intro i hi
  simp [map_pow, constantCoeff_inv, hF i hi]

/-- Defect degrees and missing-label degrees add, even with an arbitrary common prefactor. -/
theorem shifted_missing_coeff_zero (S : Finset ι) (F : ι → PowerSeries R)
    (hF : ∀ i ∈ S, constantCoeff (F i) = 1) (G : PowerSeries R) (d n : ℕ)
    (hn : n < d + S.card) :
    coeff n (X ^ d * (G * ∏ i ∈ S, (F i - 1))) = 0 := by
  have hd : (X : PowerSeries R) ^ (d + S.card) ∣
      X ^ d * (G * ∏ i ∈ S, (F i - 1)) := by
    obtain ⟨H, hH⟩ := missing_product_divisible S F hF
    refine ⟨G * H, ?_⟩
    rw [hH, pow_add]
    ring
  exact (X_pow_dvd_iff.mp hd) n hn

/-- At degree at most 24, nine defects of degree at least three cannot contribute. -/
theorem nine_defects_vanish_through_twenty_four (S : Finset ι)
    (F : ι → PowerSeries R) (hF : ∀ i ∈ S, constantCoeff (F i) = 1)
    (G : PowerSeries R) (r d n : ℕ) (hr : 9 ≤ r) (hd : 3 * r ≤ d) (hn : n ≤ 24) :
    coeff n (X ^ d * (G * ∏ i ∈ S, (F i - 1))) = 0 := by
  apply shifted_missing_coeff_zero S F hF G d n
  omega

end SigabaNeo.Wall1.MissingLabelCancellation
#print axioms SigabaNeo.Wall1.MissingLabelCancellation.mandatory_optional_product
#print axioms SigabaNeo.Wall1.MissingLabelCancellation.inverse_power_missing_coeff_zero

#print axioms SigabaNeo.Wall1.MissingLabelCancellation.nine_defects_vanish_through_twenty_four

#print axioms SigabaNeo.Wall1.MissingLabelCancellation.exactSupport_forced_product
