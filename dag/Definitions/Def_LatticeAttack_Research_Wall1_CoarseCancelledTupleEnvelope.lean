import Definitions.Def_LatticeAttack_Research_Wall1_CancelledTupleMajorant
import Definitions.Def_LatticeAttack_Research_Wall1_GeometricEnvelopeCoefficients

set_option autoImplicit true

/-! A single shifted geometric power bounds each cancelled tuple envelope. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientMajorant
open Finset PowerSeries

theorem cancelled_envelope_coarse (ρ : ℝ) (hρ : 0 ≤ ρ) (r d u t : ℕ) (hr : 1 ≤ r) :
    AbsMajorized (X^d * ((geometric ρ ^ r)^u * missingInverseEnvelope ρ r ^ t))
      (C ((r : ℝ)^t) * (X^(d+t) * geometric ρ ^ (r*(u+t)))) := by
  have hg : AbsMajorized (geometric ρ) (geometric ρ) := by
    simpa using geometric_pow_mono ρ hρ 1 1 le_rfl
  have h := (monomial_majorized d).mul
    (((hg.pow r).pow u).mul ((missingInverseEnvelope_coarse ρ hρ r hr).pow t))
  convert h using 1
  simp only [mul_pow, map_pow, pow_mul, Nat.mul_add, pow_add]
  ring

end SigabaNeo.Wall1.CoefficientMajorant
namespace SigabaNeo.Wall1.FiveSeriesDefectExpansion
open Finset PowerSeries CoefficientMajorant
open scoped Classical

/-- The exponent 5r is independent of the tuple's overlap pattern. -/
theorem cancelledTupleEnvelope_coarse (ρ : ℝ) (hρ : 0 ≤ ρ)
    {r : ℕ} (a : Fin r → Finset (Fin 5)) (hr : 1 ≤ r) :
    AbsMajorized (cancelledTupleEnvelope ρ univ a)
      (C ((r : ℝ)^(univ \ tupleSupport a).card) *
        (X^(tupleDegree a + (univ \ tupleSupport a).card) * geometric ρ ^ (5*r))) := by
  have hc : (tupleSupport a).card + (univ \ tupleSupport a).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    have hh := card_le_card (subset_univ (tupleSupport a))
    simp only [card_univ, Fintype.card_fin] at hh ⊢
    omega
  have h := cancelled_envelope_coarse ρ hρ r (tupleDegree a) (tupleSupport a).card
    (univ \ tupleSupport a).card hr
  simpa only [cancelledTupleEnvelope, hc, Nat.mul_comm r 5] using h

end SigabaNeo.Wall1.FiveSeriesDefectExpansion
#print axioms SigabaNeo.Wall1.FiveSeriesDefectExpansion.cancelledTupleEnvelope_coarse
