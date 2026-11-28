import Definitions.Def_LatticeAttack_Research_Wall1_ThirdFactorialCumulant

set_option autoImplicit true

/-! Exact fourth factorial cumulants, retaining all lower-order cancellations. -/
noncomputable section
namespace SigabaNeo.Wall1.ExponentialCoefficientRecurrence

theorem logarithmicCoefficient_four (d : ℕ → ℝ) :
    logarithmicCoefficient d 4 = d 4 - d 1*d 3 - d 2^2/2 + d 1^2*d 2 - d 1^4/4 := by
  rw [show 4 = 3+1 from rfl, logarithmicCoefficient_succ]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    show ((2 : Fin 3) : ℕ) = 2 from rfl]
  norm_num only
  rw [logarithmicCoefficient_one, logarithmicCoefficient_two, logarithmicCoefficient_three]
  ring

end SigabaNeo.Wall1.ExponentialCoefficientRecurrence
namespace SigabaNeo.Wall1.FactorialMomentTransfer
open Finset ExponentialCoefficientRecurrence

/-- At zero mean the canonical coefficients are the factorial-normalized moments. -/
theorem canonicalCorrection_at_zero (F : ℕ → ℝ) (n : ℕ) :
    canonicalCorrection F 0 n = F n / (n.factorial : ℝ) := by
  rw [canonicalCorrection_eq]
  have hz : (∑ k ∈ range n, canonicalCorrection F 0 k * transferCoefficient 0 n k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hn : n-k ≠ 0 := by have := mem_range.mp hk; omega
    simp [transferCoefficient, zero_pow hn]
  rw [hz, sub_zero]

/-- The fourth factorial cumulant in raw factorial-moment normalization. -/
theorem factorialCumulant_four (F : ℕ → ℝ) (hF : F 0 = 1) :
    factorialCumulant F 4 = F 4 - 4*F 1*F 3 - 3*(F 2)^2 +
      12*(F 1)^2*F 2 - 6*(F 1)^4 := by
  have h := logarithmicCorrection_eq_cumulant F 0 hF (n := 4) (by norm_num)
  rw [logarithmicCoefficient_four] at h
  simp only [canonicalCorrection_at_zero] at h
  norm_num at h
  linarith

end SigabaNeo.Wall1.FactorialMomentTransfer
#print axioms SigabaNeo.Wall1.FactorialMomentTransfer.factorialCumulant_four
