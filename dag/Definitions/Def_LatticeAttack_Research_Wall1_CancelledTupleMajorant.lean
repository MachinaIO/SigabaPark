import Definitions.Def_LatticeAttack_Research_Wall1_RawFiveCancelledExpansion
import Definitions.Def_LatticeAttack_Research_Wall1_InverseBernoulliMajorant

set_option autoImplicit true

/-! Cancelled tuple bounds retain every missing-label marginal factor. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientMajorant
open Finset PowerSeries

theorem AbsMajorized.finset_prod {ι : Type*} (S : Finset ι)
    (F H : ι → PowerSeries ℝ) (h : ∀ i ∈ S, AbsMajorized (F i) (H i)) :
    AbsMajorized (∏ i ∈ S, F i) (∏ i ∈ S, H i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using majorized_one
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a S)).mul (ih (fun i hi ↦ h i (mem_insert_of_mem hi)))

theorem monomial_majorized (d : ℕ) : AbsMajorized (X^d : PowerSeries ℝ) (X^d) := by
  intro n
  simp only [coeff_X_pow]
  split_ifs <;> norm_num

end SigabaNeo.Wall1.CoefficientMajorant
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries CoefficientMajorant
open scoped Classical

def cancelledTupleEnvelope (ρ : ℝ) (W : Finset (Fin 5))
    {r : ℕ} (a : Fin r → Finset (Fin 5)) : PowerSeries ℝ :=
  X^(tupleDegree a) * ((geometric ρ ^ r)^(tupleSupport a).card *
    (missingInverseEnvelope ρ r)^(W \ tupleSupport a).card)

/-- Missing input labels cost their marginal probabilities, rather than an unweighted count. -/
theorem cancelledTupleSeries_majorized (p : Fin 5 → ℝ) (ρ : ℝ)
    (W : Finset (Fin 5)) {r : ℕ} (a : Fin r → Finset (Fin 5))
    (hp : ∀ i, |p i| ≤ ρ) :
    AbsMajorized (cancelledTupleSeries p W a)
      (C (∏ i ∈ W \ tupleSupport a, |p i|) * cancelledTupleEnvelope ρ W a) := by
  have hU := AbsMajorized.finset_prod (tupleSupport a)
    (fun i ↦ ((1 + C (p i) * X)⁻¹)^r) (fun _ ↦ geometric ρ ^ r)
    (fun i _ ↦ (inverse_bernoulli (p i) ρ (hp i)).pow r)
  have hV := AbsMajorized.finset_prod (W \ tupleSupport a)
    (fun i ↦ ((1 + C (p i) * X)⁻¹)^r - 1)
    (fun i ↦ C |p i| * missingInverseEnvelope ρ r)
    (fun i _ ↦ inverse_power_sub_one (p i) ρ (hp i) r)
  have h := (monomial_majorized (tupleDegree a)).mul (hU.mul hV)
  simp only [prod_const, prod_mul_distrib, ← map_prod] at h
  convert h using 1 <;> simp only [cancelledTupleSeries, cancelledTupleEnvelope] <;> ring

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
#print axioms SigabaNeo.Wall1.FiveSeriesDefectExpansion.cancelledTupleSeries_majorized
