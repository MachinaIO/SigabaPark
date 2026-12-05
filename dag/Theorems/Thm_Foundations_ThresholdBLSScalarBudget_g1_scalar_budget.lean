import Definitions.Def_Foundations_ThresholdBLSScalarBudget

open Foundations Foundations.ThresholdBLSScalarBudget
open Pairing MerkleBounds
open ThresholdBLSExtensionCost (widthP)

theorem Foundations.ThresholdBLSScalarBudget.g1_scalar_budget : Poly ThresholdBLSScalarBudget.size (fun P => CurveScalar.bound P.val.curve P.val.q.log2) := by
  sorry
