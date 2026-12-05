import Definitions.Def_Foundations_ConvergentDepth

open Foundations

open Foundations.ConvergentDepth

theorem solution  (a b i : ℕ) : ∃ j≤2*Nat.size b,
    ((a:ℝ)/b).convergent i=((a:ℝ)/b).convergent j := by
  classical
  exact ConvergentDepth.all a b i
