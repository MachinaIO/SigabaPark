import Definitions.Def_Foundations_ThresholdGSFlatCost

open Foundations
open Foundations.ThresholdGSFlatCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open Cslib.Crypto.Protocols.SecretSharing ThresholdGSFlatVector ThresholdGSResponsePort
open Foundations.ThresholdGSFlatCost

theorem solution : ∃ K d : ℕ,∀ i : Foundations.ThresholdGSFlatCost.Inputs,(machine i.p i.L i.num i.w i.b).cost≤K*(Foundations.ThresholdGSFlatCost.size i+1)^d := by
  apply Foundations.ThresholdGSFlatCost.uniform  <;> assumption
