import Definitions.Def_Foundations_ThresholdVESSSimCost

open Foundations
open Foundations.ThresholdVESSSimCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatVector ThresholdVESSSimBatch PrimeShamirWords PrimeShamirTapeSchemes
open Foundations.ThresholdVESSSimCost

theorem solution : ∃ K d : ℕ,∀ i : Foundations.ThresholdVESSSimCost.Inputs,(tape i.P i.w i.b i.t i.fs i.pos i.neg).cost≤K*(Foundations.ThresholdVESSSimCost.size i+1)^d := by
  apply Foundations.ThresholdVESSSimCost.uniform  <;> assumption
