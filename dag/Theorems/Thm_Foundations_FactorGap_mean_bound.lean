import Definitions.Def_Foundations_Game
import Mathlib.Analysis.Real.Sqrt

open Foundations SigabaNeo

theorem Foundations.FactorGap.mean_bound (p q : ℝ) (hq : 0 ≤ q) (horder : q ≤ p)
    (hgap : p - q < 2 * Real.sqrt (Real.sqrt (p*q))) :
    0 ≤ (p+q)/2 - Real.sqrt (p*q) ∧ (p+q)/2 - Real.sqrt (p*q) < 1/2 := by
  sorry
