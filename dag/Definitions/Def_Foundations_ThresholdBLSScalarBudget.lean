import Definitions.Def_Foundations_ThresholdBLSBaseBudget

/-! Hypothesis-free bit-width budgets for the two actual scalar multiplication tapes. -/
namespace Foundations.ThresholdBLSScalarBudget
open Pairing MerkleBounds
open ThresholdBLSExtensionCost (widthP)
def size (P : Certified.Params) := widthP P+P.val.q.log2

private theorem liftWidth {f : Certified.Params → ℕ} (h : Poly widthP f) : Poly size f := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun P => (h P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold size;omega) _))⟩
private theorem scalarWidth : Poly size (fun P => P.val.q.log2) := linear (by intro P;unfold size;omega)

theorem base : Poly size (fun P => CurveScalar.bound P.val.curve P.val.q.log2) := by
  apply ThresholdBLSCurveBudget.scalar
  · exact liftWidth (((MerkleBounds.const 2).mul ThresholdBLSTwistBudget.coordWidth).add (MerkleBounds.const 1))
  · exact scalarWidth
  · exact liftWidth ThresholdBLSBaseBudget.addition

theorem twist : Poly size (fun P => (ThresholdBLSTwistScalar.machine P P.val.q.log2).bound) :=
  ThresholdBLSCurveBudget.twist _ _ (liftWidth ThresholdBLSTwistBudget.pointWidth) scalarWidth
    (liftWidth ThresholdBLSTwistBudget.addition)

end Foundations.ThresholdBLSScalarBudget
