import Definitions.Def_Foundations_ThresholdSpanCompleteSolver

open Foundations

/-- Uniform constants bound the total cost of the public packed-matrix solver by a polynomial in the number of equations, number of variables and bit length of the field characteristic. -/
theorem Foundations.ThresholdSpanCompleteSolver.uniform_cost : ∃ c k : ℕ, ∀ q [Fact q.Prime] d m,
    (ThresholdSpanCompleteSolver.machine q d m).M.cost ≤ c * (m+d+q.size+1)^k := by
  sorry
