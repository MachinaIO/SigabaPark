import Definitions.Def_Foundations_ThresholdBLSGroupedSolve

/-! Lift a width-polynomial certificate on the actual packed solver to the
entire grouped kernel computation, including mask expansion and framing. -/
namespace Foundations.ThresholdBLSSolverBudget
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape
theorem compose
    (solver : ∃ C e : ℕ,∀ (q d m : ℕ) [Fact q.Prime],
      (ThresholdSpanCompleteSolver.machine q d m).M.cost ≤ C*(m+d+q.size+1)^e) :
    ∃ C e : ℕ,∀ {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
      (M : Row counts → Linear q d),
      (ThresholdBLSGroupedSolve.machine counts M).cost ≤
        C*(n+(List.ofFn counts).sum+d+q.size+2)^e := by
  obtain ⟨a,b,prep⟩ := ThresholdBLSKernelBudget.uniform
  obtain ⟨c,k,solve⟩ := solver
  refine ⟨500000*a*c,b+k,?_⟩
  intro n d q inst counts M
  let R := (List.ofFn counts).sum
  let X := n+R+d+q.size+2
  have pre : (ThresholdBLSKernelLayout.prepare counts M (CurveField.W q)).cost≤a*X^b := by
    simpa [X,R,CurveField.W,AdditivePad.width,Nat.add_assoc] using prep counts M (CurveField.W q)
  have sol : (ThresholdSpanCompleteSolver.machine q d (ThresholdBLSGroupReply.order counts).length).M.cost ≤ c*X^k := by
    rw [ThresholdBLSGroupReply.length_order]
    exact (solve q d R).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [X];omega) _))
  exact (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 500000 pre) sol).trans_eq
    (by change 500000*(a*X^b)*(c*X^k)=500000*a*c*X^(b+k);rw [pow_add];ac_rfl))

theorem unconditional :
    ∃ C e : ℕ,∀ {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
      (M : Row counts → Linear q d),
      (ThresholdBLSGroupedSolve.machine counts M).cost ≤
        C*(n+(List.ofFn counts).sum+d+q.size+2)^e := by
  obtain ⟨c,e,h⟩ := ThresholdSpanSharedSolver.cost_poly
  exact compose ⟨c,e,fun q d m _ => h q d m⟩

end Foundations.ThresholdBLSSolverBudget
