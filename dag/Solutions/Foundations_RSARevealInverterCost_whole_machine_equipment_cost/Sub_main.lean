import Definitions.Def_Foundations_RSARevealInverterCost

open Foundations Foundations.RSARevealInverterCost SigabaNeo

theorem solution : ∃ C d : ℕ,∀ x : Arg,(RSARevealInverter.inverter x.A x.rp x.bs x.b x.T x.ms).cost≤C*(size x+1)^d := by
  exact Foundations.RSARevealInverterCost.complete
