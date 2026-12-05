import Definitions.Def_Foundations_RSARevealLayoutCost

open Foundations Foundations.RSARevealLayoutCost Foundations.RSARevealInverterCost

theorem solution : Q (fun x => (inputR x).bound) := by
  exact Foundations.RSARevealLayoutCost.inputCost
