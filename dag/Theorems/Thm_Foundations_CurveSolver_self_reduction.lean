import Definitions.Def_Foundations_CurveSolver

open SigabaNeo Foundations Foundations.CurveAffine Foundations.CurveSolver

theorem Foundations.CurveSolver.self_reduction (P : EC) (h : P.Valid) [NeZero P.q] (T : ℕ) (A : Machine) (a : ZMod P.q) :
    (solve P T A).M.cost≤factor P T*A.cost ∧
    (∀ z∈((solve P T A).M.run (P.elt a.val)).support,z=[] ∨ z=scalarWord P a.val) ∧
    |prob ((solve P T A).M.run (P.elt a.val)) (·=scalarWord P a.val) -
      prob (LogShift.reference (group P) A) (·=true)| ≤ (P.q:ℝ)/2^T := by
  sorry
