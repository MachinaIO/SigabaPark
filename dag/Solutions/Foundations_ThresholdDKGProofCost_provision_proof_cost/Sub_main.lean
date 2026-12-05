import Definitions.Def_Foundations_ThresholdDKGProofCost

open Foundations
open Foundations.ThresholdDKGProofCost
open SigabaNeo MerkleBounds ThresholdDKGProofPipeline GenericThresholdSig.KeyGenTape
open GenericThresholdDec.UniformCost
open Foundations.ThresholdDKGProofCost

theorem solution : ∃ K d : ℕ,∀ i : Foundations.ThresholdDKGProofCost.Inputs,
    (machine i.F i.p i.E i.n i.B i.J i.plan i.finish).cost ≤ K*(Foundations.ThresholdDKGProofCost.size i+1)^d := by
  apply Foundations.ThresholdDKGProofCost.uniform  <;> assumption
