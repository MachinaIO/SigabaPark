import Definitions.Def_Foundations_ThresholdSpanSharedSolver

open Foundations Foundations.ThresholdSpanSharedSolver ShamirRoot

/-- The selected recursive machine occurs once in each row and its certified bound factors linearly out of the row bound. -/
theorem Foundations.ThresholdSpanSharedSolver.shared_pivot_step (q : ℕ) [Fact q.Prime] (m n : ℕ) (sub : Stage) :
    (step q m n sub).bound=factor q m n*sub.bound := by
  sorry
