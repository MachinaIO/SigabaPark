import Definitions.Def_Foundations_RSARevealRuntimeCost

open Foundations Foundations.RSARevealRuntimeCost SigabaNeo

theorem solution : ∃ C d : ℕ,∀ (A : Machine 1) (p s n : ℕ),
    (RSARevealRuntime.machine A p s n).cost≤C*(A.cost+p+s+n+1)^d := by
  exact Foundations.RSARevealRuntimeCost.simulator
