import Definitions.Def_LatticeAttack_Research_Wall1_CancelledTupleMajorant
import Definitions.Def_LatticeAttack_Research_Wall1_GeometricEnvelopeCoefficients

set_option autoImplicit true

/-! Nonnegative coefficients of the common cancelled-tuple envelope. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries CoefficientMajorant

theorem cancelledTupleEnvelope_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ)
    (W : Finset (Fin 5)) {r : ℕ} (a : Fin r → Finset (Fin 5)) (n : ℕ) :
    0 ≤ coeff n (cancelledTupleEnvelope ρ W a) := by
  have hg : AbsMajorized (geometric ρ) (geometric ρ) := by
    simpa using geometric_pow_mono ρ hρ 1 1 le_rfl
  have hx : AbsMajorized (X : PowerSeries ℝ) X := by
    simpa using monomial_majorized 1
  have hm : AbsMajorized (missingInverseEnvelope ρ r) (missingInverseEnvelope ρ r) :=
    (hx.mul hg).mul (AbsMajorized.finset_sum (range r) _ _ (fun j _ ↦ hg.pow j))
  exact ((monomial_majorized (tupleDegree a)).mul
    (((hg.pow r).pow (tupleSupport a).card).mul
      (hm.pow (W \ tupleSupport a).card))).nonneg n

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
