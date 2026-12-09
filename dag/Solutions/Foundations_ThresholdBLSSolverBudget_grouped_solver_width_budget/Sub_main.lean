import Definitions.Def_Foundations_ThresholdBLSSolverBudget

open Foundations Foundations.ThresholdBLSSolverBudget
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape

theorem solution :
    ∃ C e : ℕ,∀ {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
      (M : Row counts → Linear q d),
      (ThresholdBLSGroupedSolve.machine counts M).cost ≤
        C*(n+(List.ofFn counts).sum+d+q.size+2)^e := by
  exact Foundations.ThresholdBLSSolverBudget.unconditional
