import Definitions.Def_Foundations_ThresholdBLSSolverBudget

open Foundations Foundations.ThresholdBLSSolverBudget
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape

theorem Foundations.ThresholdBLSSolverBudget.actual_solver_composition
    (solver : ∃ C e : ℕ,∀ (q d m : ℕ) [Fact q.Prime],
      (ThresholdSpanCompleteSolver.machine q d m).M.cost ≤ C*(m+d+q.size+1)^e) :
    ∃ C e : ℕ,∀ {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
      (M : Row counts → Linear q d),
      (ThresholdBLSGroupedSolve.machine counts M).cost ≤
        C*(n+(List.ofFn counts).sum+d+q.size+2)^e := by
  sorry
