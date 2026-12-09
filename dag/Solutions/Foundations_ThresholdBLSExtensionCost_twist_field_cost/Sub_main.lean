import Definitions.Def_Foundations_ThresholdBLSExtensionCost

open Foundations
open Foundations.ThresholdBLSExtensionCost
open SigabaNeo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadratic
open ThresholdBLSQuadraticCode

theorem solution (is : List Instr) (n : ℕ) : Poly widthP (fun P => (compile P is n).bound) := by
  apply Foundations.ThresholdBLSExtensionCost.program <;> assumption
