import Definitions.Def_Foundations_LogFieldSolver

open SigabaNeo Foundations Foundations.LogFieldSolver Foundations.LogFieldShift

theorem Foundations.LogFieldSolver.self_reduction (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (A : Machine) (a : ZMod P.q) :
    (solve P h T A).M.cost ≤ factor P h T * A.cost ∧
    (∀ w ∈ ((solve P h T A).M.run (encoding P a)).support, w=[] ∨ w=Schnorr.sc P a.val) ∧
    |prob ((solve P h T A).M.run (encoding P a)) (· = Schnorr.sc P a.val) -
      prob (LogShift.reference P.desc A) (· = true)| ≤ (P.q : ℝ)/2^T := by
  sorry
