import Definitions.Def_LatticeAttack_Research_Wall1_MissingLabelCancellation
import Definitions.Def_LatticeAttack_Research_Wall1_SupportLocality

set_option autoImplicit true

/-! Coefficient extraction commutes with mandatory-label support cancellation. -/
noncomputable section
namespace SigabaNeo.Wall1.MissingLabelCancellation
open Finset PowerSeries ExactSupportReconstruction
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

theorem exactSupport_const_mul (c : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :
    exactSupport (fun A ↦ c * f A) S = c * exactSupport f S := by
  unfold exactSupport
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
  rw [← mul_sum]
  ring

theorem optional_coeff_product (U S : Finset ι) (hUS : Disjoint U S)
    (F : ι → PowerSeries ℝ) (G : PowerSeries ℝ) (n : ℕ) :
    (∑ A ∈ S.powerset, (-1 : ℝ)^(S.card-A.card) *
      coeff n (G * ∏ i ∈ U ∪ A, F i)) =
      coeff n (G * ((∏ i ∈ U, F i) * ∏ i ∈ S, (F i - 1))) := by
  have h := congrArg (fun H : PowerSeries ℝ ↦ coeff n (G * H))
    (mandatory_optional_product U S hUS F)
  rw [mul_sum, map_sum] at h
  have he (k : ℕ) (P : PowerSeries ℝ) :
      coeff n (G * ((-1 : PowerSeries ℝ)^k * P)) =
        (-1 : ℝ)^k * coeff n (G * P) := by
    have hs : (-1 : PowerSeries ℝ)^k = C ((-1 : ℝ)^k) := by simp
    rw [hs, show G * (C ((-1 : ℝ)^k) * P) = C ((-1 : ℝ)^k) * (G * P) by ring,
      coeff_C_mul]
  simpa only [he] using h

theorem exactSupport_forced_coeff_product (U S : Finset ι) (hUS : Disjoint U S)
    (F : ι → PowerSeries ℝ) (G : PowerSeries ℝ) (n : ℕ) :
    exactSupport (fun A ↦ if U ⊆ A then coeff n (G * ∏ i ∈ A, F i) else 0) (U ∪ S) =
      coeff n (G * ((∏ i ∈ U, F i) * ∏ i ∈ S, (F i - 1))) := by
  rw [exactSupport_disjoint_union _ U S hUS, sum_eq_single U]
  · simpa using optional_coeff_product U S hUS F G n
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

end SigabaNeo.Wall1.MissingLabelCancellation
#print axioms SigabaNeo.Wall1.MissingLabelCancellation.exactSupport_forced_coeff_product
