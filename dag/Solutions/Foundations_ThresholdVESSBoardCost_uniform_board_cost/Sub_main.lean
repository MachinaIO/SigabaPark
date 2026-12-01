import Definitions.Def_Foundations_ThresholdVESSBoardCost

open Foundations
open Foundations.ThresholdVESSBoardCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatVector ThresholdVESSBoardTape
open Foundations.ThresholdVESSBoardCost

theorem solution : ∃ K d : ℕ,∀ i : Foundations.ThresholdVESSBoardCost.Inputs,(tape i.x i.k i.P i.w i.b).cost≤K*(Foundations.ThresholdVESSBoardCost.size i+1)^d := by
  apply Foundations.ThresholdVESSBoardCost.uniform  <;> assumption
