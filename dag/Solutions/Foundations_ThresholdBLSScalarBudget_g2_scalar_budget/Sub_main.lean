import Definitions.Def_Foundations_ThresholdBLSScalarBudget

open Foundations Foundations.ThresholdBLSScalarBudget
open Pairing MerkleBounds
open ThresholdBLSExtensionCost (widthP)

theorem solution : Poly ThresholdBLSScalarBudget.size (fun P => (ThresholdBLSTwistScalar.machine P P.val.q.log2).bound) := by
  exact Foundations.ThresholdBLSScalarBudget.twist
