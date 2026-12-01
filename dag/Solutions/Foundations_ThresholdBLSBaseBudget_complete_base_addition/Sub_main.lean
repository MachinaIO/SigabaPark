import Definitions.Def_Foundations_ThresholdBLSBaseBudget

open Foundations Foundations.ThresholdBLSBaseBudget
open SigabaNeo SigabaNeo.Lattices.Algo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot
open CurveField CurveAffine CurvePoint CurveCase
open ThresholdBLSTwistBudget (B fieldWidth coordWidth)

theorem solution : B (fun P => (CurvePoint.addition (C P)).bound) := by
  exact Foundations.ThresholdBLSBaseBudget.addition
