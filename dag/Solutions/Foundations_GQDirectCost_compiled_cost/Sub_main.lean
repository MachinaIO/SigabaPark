import Definitions.Def_Foundations_GQDirectCost

open SigabaNeo Cslib Foundations
open Foundations.GQDirectCost Foundations.GQDirectTape

/-- Public widths, exponent size and three-channel attacker cost suffice for one uniform polynomial. -/
theorem solution : ∃ K d : ℕ,∀ i : Inputs,(inverter i.p i.w i.h i.n i.e i.A).cost≤K*(size i+1)^d := by
  exact Foundations.GQDirectCost.uniform
