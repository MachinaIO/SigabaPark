import Definitions.Def_Foundations_ThresholdGapRosterLoss

open Foundations
open Foundations.ThresholdGapRosterLoss
open SigabaNeo Cslib ThresholdGapPKEPort ThresholdGapChosen ThresholdGapChosenBound
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open Foundations.ThresholdGapRosterLoss

theorem solution (n : ℕ) : number n n 0+1=2^n := by
  apply Foundations.ThresholdGapRosterLoss.full_threshold_count (n:=n) <;> assumption
