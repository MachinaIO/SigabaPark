import Definitions.Def_Foundations_ThresholdBLSFieldCost

open Foundations
open Foundations.ThresholdBLSFieldCost
open SigabaNeo SigabaNeo.Lattices.Algo MerkleBounds GQCost ShamirRoot RSAHashWires RSAHashStages CurveField

theorem solution (code : List Instr) (n : ℕ) : Poly W (fun p => (compile p code n).bound) := by
  apply Foundations.ThresholdBLSFieldCost.program <;> assumption
