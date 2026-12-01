import Definitions.Def_Foundations_ThresholdBLSScalarBudget

open Foundations Foundations.ThresholdBLSScalarBudget
open Pairing MerkleBounds
open ThresholdBLSExtensionCost (widthP)

theorem solution : Poly ThresholdBLSScalarBudget.size (fun P => CurveScalar.bound P.val.curve P.val.q.log2) := by
  exact Foundations.ThresholdBLSScalarBudget.base
