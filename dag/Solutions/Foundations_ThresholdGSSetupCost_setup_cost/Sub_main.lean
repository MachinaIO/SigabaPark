import Definitions.Def_Foundations_ThresholdGSSetupCost

open Foundations
open Foundations.ThresholdGSSetupCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSInternalSetup PrimeShamirTapeSchemes
open Foundations.ThresholdGSSetupCost

theorem solution : ∃ K d : ℕ,∀ i : Foundations.ThresholdGSSetupCost.Inputs,(machine i.p i.L i.num i.w i.b i.t i.g).cost≤K*(Foundations.ThresholdGSSetupCost.size i+1)^d := by
  apply Foundations.ThresholdGSSetupCost.uniform  <;> assumption
