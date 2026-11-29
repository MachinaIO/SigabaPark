import Definitions.Def_LatticeAttack_Research_Wall1_GaussianResiduePoisson
import Definitions.Def_LatticeAttack_Research_Wall1_GaussianResidueExpansion

/-! The exact finite Fourier transform relation between reflected residue Gaussians. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.PeriodizedGaussianRelation
open Finset FiniteFourierRelation
variable {q : ℕ} [NeZero q]

/-- The real part of the modular character has the expected integer-lift phase. -/
theorem character_mul_int_re (r : ZMod q) (k : ℤ) :
    (ZMod.stdAddChar (r * (k : ZMod q))).re =
      Real.cos (2*Real.pi*k*((r.val : ℝ)/(q : ℝ))) := by
  have hcast : r * (k : ZMod q) = (((r.val : ℤ)*k : ℤ) : ZMod q) := by simp
  rw [hcast, ZMod.stdAddChar_coe]
  have he : (2 * (Real.pi : ℂ) * Complex.I * (((r.val : ℤ)*k : ℤ) : ℂ) / q) =
      ((2*Real.pi*k*((r.val : ℝ)/(q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_re]
  simp

/-- Real-part Fourier expansion, with convergence justified by weighted residue summation. -/
theorem weight_eq_fourier_re {β : ℝ} (hβ : 0 < β) (r : ZMod q) :
    weight β r = Real.sqrt (Real.pi/(β*(q : ℝ)^2)) *
      (transform (fun t ↦ (weight (Real.pi^2/(β*(q : ℝ)^2)) t : ℂ)) r).re := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hα : 0 < Real.pi^2/(β*(q : ℝ)^2) := by positivity
  have h := GaussianResidueExpansion.weighted_sum_eq hα
    (fun t : ZMod q ↦ (ZMod.stdAddChar (r*t)).re)
  have ht (a : ℝ) : (transform (fun t ↦ (weight a t : ℂ)) r).re =
      ∑ t, weight a t * (ZMod.stdAddChar (r*t)).re := by
    simp [transform, Complex.mul_re, mul_comm]
  rw [ht, h]
  simp_rw [character_mul_int_re]
  exact weight_poisson hβ r

/-- Reflected periodized Gaussian weights are finite Fourier transforms of each other.
The square-root factor includes the complete 1/q normalization. -/
theorem weight_eq_scaled_transform {β : ℝ} (hβ : 0 < β) (r : ZMod q) :
    (weight β r : ℂ) = (Real.sqrt (Real.pi/(β*(q : ℝ)^2)) : ℂ) *
      transform (fun t ↦ (weight (Real.pi^2/(β*(q : ℝ)^2)) t : ℂ)) r := by
  obtain ⟨v,hv⟩ := Complex.conj_eq_iff_real.mp
    (transform_real_even (weight (Real.pi^2/(β*(q : ℝ)^2))) (weight_even _) r)
  have h := weight_eq_fourier_re hβ r
  rw [hv, Complex.ofReal_re] at h
  rw [hv, ← Complex.ofReal_mul, ← h]

end SigabaNeo.Wall1.PeriodizedGaussianRelation
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.weight_eq_scaled_transform
