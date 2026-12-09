import Definitions.Def_Foundations_Game
import Mathlib.Analysis.Real.Sqrt

open Foundations SigabaNeo

theorem solution (p q : ℝ) (hq : 0 ≤ q) (horder : q ≤ p)
    (hgap : p - q < 2 * Real.sqrt (Real.sqrt (p*q))) :
    0 ≤ (p+q)/2 - Real.sqrt (p*q) ∧ (p+q)/2 - Real.sqrt (p*q) < 1/2 := by
  have hp : 0 ≤ p := hq.trans horder
  have hs := Real.sq_sqrt (mul_nonneg hp hq)
  have hr := Real.sq_sqrt (Real.sqrt_nonneg (p*q))
  have hd := mul_self_lt_mul_self (sub_nonneg.mpr horder) hgap
  constructor
  · by_contra! h
    have hlt : (p+q)/2 < Real.sqrt (p*q) := by linarith
    nlinarith [mul_self_lt_mul_self (show 0 ≤ (p+q)/2 by positivity) hlt, sq_nonneg (p-q)]
  · by_contra! h
    have hle : Real.sqrt (p*q) + 1/2 ≤ (p+q)/2 := by linarith
    nlinarith [mul_self_le_mul_self (show 0 ≤ Real.sqrt (p*q) + 1/2 by positivity) hle]
