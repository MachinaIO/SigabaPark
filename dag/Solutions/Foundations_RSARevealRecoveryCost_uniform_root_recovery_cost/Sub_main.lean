import Definitions.Def_Foundations_RSARevealRecoveryCost

open Foundations Foundations.RSARevealRecoveryCost Foundations.RSARevealLayoutCost

theorem solution : Q (fun x => (RSARevealRecovery.machine x.rp x.bs).M.cost) := by
  exact Foundations.RSARevealRecoveryCost.recovery
