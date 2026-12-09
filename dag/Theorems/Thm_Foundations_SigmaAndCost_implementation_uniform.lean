import Definitions.Def_Foundations_SigmaAndCost

open SigabaNeo Cslib Foundations
open Foundations.SigmaAndABI Foundations.SigmaAndCost

/-- The sum of the five AND machine costs has one fixed polynomial bound in the two component implementations and field widths. -/
theorem Foundations.SigmaAndCost.implementation_uniform : ∃ K d : ℕ,∀ i : Inputs,SigmaProtocol.cost (implementation i.A i.B i.p i.h)≤K*(size i+1)^d := by
  sorry
