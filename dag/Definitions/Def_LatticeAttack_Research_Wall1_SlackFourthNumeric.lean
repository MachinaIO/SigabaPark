import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option autoImplicit true

/-! Kernel-checked rational arithmetic for the fourth-order Gaussian certificate. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SigabaNeo.Wall1.SlackFourthNumeric

def rationalUpper : ℚ := 3329^2 * (68/25 : ℚ)^779 * 25500000^519 / 3329^1200

theorem rationalUpper_le : rationalUpper ≤ (1:ℚ)/10^36 := by decide +kernel

theorem exp_779_le : Real.exp 779 ≤ (68/25 : ℝ)^779 := by
  have h : Real.exp 1 ≤ (68/25 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le h 779
  simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using hp

theorem realUpper_le : (3329:ℝ)^2 * (68/25 : ℝ)^779 * 25500000^519 / 3329^1200 ≤
    (1:ℝ)/10^36 := by
  have h := (Rat.cast_le (K := ℝ)).mpr rationalUpper_le
  unfold rationalUpper at h
  push_cast at h
  exact h

end SigabaNeo.Wall1.SlackFourthNumeric
#print axioms SigabaNeo.Wall1.SlackFourthNumeric.rationalUpper_le
#print axioms SigabaNeo.Wall1.SlackFourthNumeric.realUpper_le
