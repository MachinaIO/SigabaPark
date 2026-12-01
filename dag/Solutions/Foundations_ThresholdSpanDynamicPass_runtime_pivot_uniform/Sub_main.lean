import Definitions.Def_Foundations_ThresholdSpanDynamicPass

open Foundations Foundations.ThresholdSpanDynamicPass

theorem solution : ∃ K e : ℕ,∀ s : Params,(machine s.q s.m s.n).cost≤K*(size s+1)^e :=
  Foundations.ThresholdSpanDynamicPass.uniform 
