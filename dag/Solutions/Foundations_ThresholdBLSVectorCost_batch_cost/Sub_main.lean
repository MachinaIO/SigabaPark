import Definitions.Def_Foundations_ThresholdBLSVectorCost

open Foundations
open Foundations.ThresholdBLSVectorCost
open SigabaNeo RSAHashWires RSAHashStages ShamirRoot MerkleBounds ThresholdBLSRowBatch
open Pairing ThresholdBLSRowTape

theorem solution : ∃ C d : ℕ,∀ i : Inputs,(batch i.p i.n i.w i.worker).cost≤C*(size i+1)^d := by
  apply Foundations.ThresholdBLSVectorCost.uniform <;> assumption
