import Definitions.Def_Foundations_ThresholdSpanSharedSolver

open Foundations Foundations.ThresholdSpanSharedSolver ShamirRoot

theorem solution (q : ℕ) [Fact q.Prime] (m n : ℕ) (sub : Stage) :
    (step q m n sub).bound=factor q m n*sub.bound :=
  ThresholdSpanSharedSolver.step_bound q m n sub
