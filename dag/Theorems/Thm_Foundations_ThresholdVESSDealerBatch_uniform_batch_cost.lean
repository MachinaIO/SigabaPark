import Definitions.Def_Foundations_ThresholdVESSDealerBatch

open Foundations Foundations.ThresholdVESSDealerBatch
open SigabaNeo Cslib Cslib.Probability MerkleBounds ThresholdVESSFullTape
open ThresholdVESSFullCost (Inputs)
open scoped ENNReal

/-- One polynomial bounds the complete repeated simulator and its observer. -/
theorem Foundations.ThresholdVESSDealerBatch.uniform_batch_cost : ∃ K e : ℕ,∀ i : Budget,(batch i).cost≤K*(size i+1)^e := by
  sorry
