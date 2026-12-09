import Definitions.Def_Foundations_ThresholdSpanPivotCost

open Foundations Foundations.ThresholdSpanPivotCost
open SigabaNeo SigabaNeo.Lattices.Algo MerkleBounds GQCost ShamirRoot RSAHashWires RSAHashStages CurveField
open ThresholdSpanPivotTape ThresholdSpanPivotBatch

/-- Uniform constants bound the clock and machine description of the prepared pivot batch by a polynomial in field width, packet length, and the number of cells. -/
theorem Foundations.ThresholdSpanPivotCost.forward_batch_uniform : ∃ K e : ℕ,∀ q L m : ℕ,(batch q L m).cost≤K*(W q+L+m+1)^e := by
  sorry
