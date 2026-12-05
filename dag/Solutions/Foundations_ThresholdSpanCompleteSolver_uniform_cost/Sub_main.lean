import Definitions.Def_Foundations_ThresholdSpanCompleteSolver

open Foundations

theorem solution : ∃ c k : ℕ, ∀ q [Fact q.Prime] d m,
    (ThresholdSpanCompleteSolver.machine q d m).M.cost ≤ c * (m+d+q.size+1)^k :=
  ThresholdSpanSharedSolver.cost_poly
