import Definitions.Def_Foundations_ThresholdVESSFullCost

open Foundations Foundations.ThresholdVESSFullCost
open Foundations.ThresholdVESSFullTape

theorem solution : ∃ K a : ℕ,∀ i : Inputs,(fullTape i.P i.k i.d i.w i.b i.t i.x).cost≤K*(size i+1)^a :=
  Foundations.ThresholdVESSFullCost.uniform
