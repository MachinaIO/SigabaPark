import Definitions.Def_Foundations_ThresholdGSCompleteCost

open Foundations
open Foundations.ThresholdGSCompleteCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdGSFlatSession ThresholdGSCompleteTape
open Foundations.ThresholdGSCompleteCost

theorem solution : ∃ K d : ℕ,∀ i : Foundations.ThresholdGSCompleteCost.Inputs,(machine i.p i.L i.num i.w i.b i.t i.h i.g i.A).cost≤K*(Foundations.ThresholdGSCompleteCost.size i+1)^d := by
  apply Foundations.ThresholdGSCompleteCost.uniform  <;> assumption
