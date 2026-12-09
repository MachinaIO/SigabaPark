import Definitions.Def_Foundations_ThresholdSpanRestoreCost

open Foundations Foundations.ThresholdSpanRestoreCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashWires RSAHashStages MerkleBounds GQCost ShamirRoot CurveField
open ThresholdSpanRestoreTape
open ThresholdSpanMatrixPass (get)

theorem solution : ∃ K e : ℕ,∀ i : Foundations.ThresholdSpanRestoreCost.Inputs,(ThresholdSpanRestoreTape.machine i.q i.j).bound≤K*(Foundations.ThresholdSpanRestoreCost.size i+1)^e :=
  Foundations.ThresholdSpanRestoreCost.uniform 
