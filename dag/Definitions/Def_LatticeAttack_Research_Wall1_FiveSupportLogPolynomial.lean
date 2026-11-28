import Definitions.Def_LatticeAttack_Research_Wall1_FifthFactorialCumulant
import Definitions.Def_LatticeAttack_Research_Wall1_CanonicalLogSeriesBridge
import Definitions.Def_LatticeAttack_Research_Wall1_ExactSupportReconstruction
import Definitions.Def_LatticeAttack_Research_Wall1_TripleSupportAlgebra

set_option autoImplicit true

/-! Fifth exact-support logarithmic coefficient under symbolic pair factorization. -/
noncomputable section
namespace SigabaNeo.Wall1.FiveSupportLogPolynomial
open Finset ExactSupportReconstruction ExponentialCoefficientRecurrence
open scoped Classical

/-- Subset moments with singleton and pair moments fixed to products of marginals. -/
def subsetMoment (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ) (A : Finset (Fin 5)) : ℝ :=
  if A.card ≤ 2 then ∏ i ∈ A, p i else m A

/-- Coefficients of the probability generating polynomial on one input support. -/
def supportCoeff (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (S : Finset (Fin 5)) (n : ℕ) : ℝ :=
  ∑ A ∈ S.powerset, if A.card = n then subsetMoment p m A else 0

def defect (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ) (S : Finset (Fin 5)) : ℝ :=
  m S - ∏ i ∈ S, p i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- Mobius extraction of the fifth log coefficient yields the corrected five-hit expression. -/
theorem exactSupport_log_five (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ) :
    exactSupport (fun S ↦ logarithmicCoefficient (supportCoeff p m S) 5) {0,1,2,3,4} =
      defect p m {0,1,2,3,4} -
        (p 0 * defect p m {1,2,3,4} + p 1 * defect p m {0,2,3,4} +
         p 2 * defect p m {0,1,3,4} + p 3 * defect p m {0,1,2,4} +
         p 4 * defect p m {0,1,2,3}) +
        (p 0*p 1*defect p m {2,3,4} + p 0*p 2*defect p m {1,3,4} +
         p 0*p 3*defect p m {1,2,4} + p 0*p 4*defect p m {1,2,3} +
         p 1*p 2*defect p m {0,3,4} + p 1*p 3*defect p m {0,2,4} +
         p 1*p 4*defect p m {0,2,3} + p 2*p 3*defect p m {0,1,4} +
         p 2*p 4*defect p m {0,1,3} + p 3*p 4*defect p m {0,1,2}) := by
  simp [exactSupport, sum_powerset_insert, sum_powerset_singleton,
    logarithmicCoefficient_five, supportCoeff, subsetMoment, defect]
  ring

/-- The polynomial identity applies to any normalized family with these moment coefficients. -/
theorem exactSupport_formal_log_five (p : Fin 5 → ℝ) (m : Finset (Fin 5) → ℝ)
    (F : Finset (Fin 5) → PowerSeries ℝ)
    (hF : ∀ S, PowerSeries.constantCoeff (F S) = 1)
    (hcoeff : ∀ S n, PowerSeries.coeff n (F S) = supportCoeff p m S n) :
    exactSupport (fun S ↦ PowerSeries.coeff 5 (PowerSeries.logOf (F S))) {0,1,2,3,4} =
      defect p m {0,1,2,3,4} -
        (p 0 * defect p m {1,2,3,4} + p 1 * defect p m {0,2,3,4} +
         p 2 * defect p m {0,1,3,4} + p 3 * defect p m {0,1,2,4} +
         p 4 * defect p m {0,1,2,3}) +
        (p 0*p 1*defect p m {2,3,4} + p 0*p 2*defect p m {1,3,4} +
         p 0*p 3*defect p m {1,2,4} + p 0*p 4*defect p m {1,2,3} +
         p 1*p 2*defect p m {0,3,4} + p 1*p 3*defect p m {0,2,4} +
         p 1*p 4*defect p m {0,2,3} + p 2*p 3*defect p m {0,1,4} +
         p 2*p 4*defect p m {0,1,3} + p 3*p 4*defect p m {0,1,2}) := by
  have he (S : Finset (Fin 5)) : PowerSeries.coeff 5 (PowerSeries.logOf (F S)) =
      logarithmicCoefficient (supportCoeff p m S) 5 := by
    rw [coeff_logOf_eq _ (hF S)]
    simp_rw [hcoeff]
  simp_rw [he]
  exact exactSupport_log_five p m

end SigabaNeo.Wall1.FiveSupportLogPolynomial
#print axioms SigabaNeo.Wall1.FiveSupportLogPolynomial.exactSupport_log_five
#print axioms SigabaNeo.Wall1.FiveSupportLogPolynomial.exactSupport_formal_log_five
