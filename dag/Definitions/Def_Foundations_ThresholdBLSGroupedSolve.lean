import Definitions.Def_Foundations_ThresholdBLSKernelBudget
import Definitions.Def_Foundations_ThresholdSpanCompleteSolver

/-! Instantiate the grouped BLS solver with the public packed elimination machine. -/
namespace Foundations.ThresholdBLSGroupedSolve
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d)
noncomputable def machine :=
  (ThresholdBLSKernelLayout.prepare counts M (CurveField.W q)).andThenLin
    (ThresholdSpanCompleteSolver.machine q d (ThresholdBLSGroupReply.order counts).length).M

theorem run (J : Finset (Fin n))
    (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,((machine counts M).run (List.ofFn fun i => decide (i∈J))).map
      (ThresholdSpanCompleteSolver.decode q d) = PMF.pure (some u) ∧
      ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  exact ThresholdBLSKernelLayout.installed counts M (CurveField.W q) _ _
    (fun rs => ThresholdSpanCompleteSolver.run rs) J denied

theorem cost :
    let R := (List.ofFn counts).sum
    (machine counts M).cost ≤ 500000*ThresholdBLSKernelBudget.budget ⟨n,R,d,CurveField.W q⟩*
      (ThresholdSpanCompleteSolver.machine q d R).bound := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (ThresholdBLSKernelBudget.framing counts M _))
  rw [ThresholdBLSGroupReply.length_order]
  exact ShamirRoot.Stage.cost _

end Foundations.ThresholdBLSGroupedSolve
