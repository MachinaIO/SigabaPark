import Definitions.Def_LatticeAttack_Research_Wall1_FourthFactorialCumulant

set_option autoImplicit true

/-! Exact fifth factorial cumulants with all lower-order terms retained. -/
noncomputable section
namespace SigabaNeo.Wall1.ExponentialCoefficientRecurrence

theorem logarithmicCoefficient_five (d : ℕ → ℝ) :
    logarithmicCoefficient d 5 = d 5 - d 1*d 4 - d 2*d 3 + d 1^2*d 3 +
      d 1*d 2^2 - d 1^3*d 2 + d 1^5/5 := by
  rw [show 5 = 4+1 from rfl, logarithmicCoefficient_succ]
  simp [Fin.sum_univ_succ]
  rw [logarithmicCoefficient_one, logarithmicCoefficient_two,
    logarithmicCoefficient_three, logarithmicCoefficient_four]
  ring

end SigabaNeo.Wall1.ExponentialCoefficientRecurrence
namespace SigabaNeo.Wall1.FactorialMomentTransfer
open ExponentialCoefficientRecurrence

/-- Fifth factorial cumulant in raw factorial-moment normalization. -/
theorem factorialCumulant_five (F : ℕ → ℝ) (hF : F 0 = 1) :
    factorialCumulant F 5 = F 5 - 5*F 1*F 4 - 10*F 2*F 3 +
      20*(F 1)^2*F 3 + 30*F 1*(F 2)^2 - 60*(F 1)^3*F 2 + 24*(F 1)^5 := by
  have h := logarithmicCorrection_eq_cumulant F 0 hF (n := 5) (by norm_num)
  rw [logarithmicCoefficient_five] at h
  simp only [canonicalCorrection_at_zero] at h
  norm_num at h
  linarith

end SigabaNeo.Wall1.FactorialMomentTransfer
#print axioms SigabaNeo.Wall1.FactorialMomentTransfer.factorialCumulant_five
