import Definitions.Def_Foundations_ThresholdVESSDealerBatch

open Foundations Foundations.ThresholdVESSDealerBatch
open SigabaNeo Cslib Cslib.Probability MerkleBounds ThresholdVESSFullTape
open ThresholdVESSFullCost (Inputs)
open scoped ENNReal

theorem solution : ∃ K e : ℕ,∀ i : Budget,(batch i).cost≤K*(size i+1)^e :=
  Foundations.ThresholdVESSDealerBatch.cost 
