import Definitions.Def_Foundations_ThresholdSpanPivotCost

open Foundations Foundations.ThresholdSpanPivotCost
open SigabaNeo SigabaNeo.Lattices.Algo MerkleBounds GQCost ShamirRoot RSAHashWires RSAHashStages CurveField
open ThresholdSpanPivotTape ThresholdSpanPivotBatch

theorem solution : ∃ K e : ℕ,∀ q L m : ℕ,(batch q L m).cost≤K*(W q+L+m+1)^e :=
  Foundations.ThresholdSpanPivotCost.uniform 
