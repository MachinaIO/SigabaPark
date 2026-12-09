import Definitions.Def_Foundations_ThresholdBLSGroupedSolve

open Foundations Foundations.ThresholdBLSGroupedSolve
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d)

theorem Foundations.ThresholdBLSGroupedSolve.compiled_cost :
    let R := (List.ofFn counts).sum
    (machine counts M).cost ≤ 500000*ThresholdBLSKernelBudget.budget ⟨n,R,d,CurveField.W q⟩*
      (ThresholdSpanCompleteSolver.machine q d R).bound := by
  sorry
