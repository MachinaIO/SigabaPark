import Definitions.Def_Foundations_ThresholdVESSFullCost

open Foundations Foundations.ThresholdVESSFullCost
open Foundations.ThresholdVESSFullTape

/-- The whole proof simulator has uniform polynomial cost in the board dimensions, group and field widths and sampling precision, including the normalization of public proof statements. -/
theorem Foundations.ThresholdVESSFullCost.raw_board_simulator_cost : ∃ K a : ℕ,∀ i : Inputs,(fullTape i.P i.k i.d i.w i.b i.t i.x).cost≤K*(size i+1)^a := by
  sorry
