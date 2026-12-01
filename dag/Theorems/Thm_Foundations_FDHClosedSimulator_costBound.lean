import Definitions.Def_Foundations_FDHClosedSimulator

open Foundations SigabaNeo Cslib ROM FDHClosedSimulator

/-- Uniform polynomial cost of the closed fixed-key FDH simulator in the ROM. It includes both simulated channels, the lazy cache and the public permutation evaluator, with constants fixed before all keys, bounds and adversaries. -/
theorem Foundations.FDHClosedSimulator.costBound : ∃ K d : ℕ,∀ u : FDHNativeCost.Inputs,
    (machine u.h u.pw u.pk u.M u.A).cost≤K*(FDHNativeCost.size u+1)^d := by sorry
