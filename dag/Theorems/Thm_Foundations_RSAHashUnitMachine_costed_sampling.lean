import Definitions.Def_Foundations_Impl_RSAHashUnitCost

open SigabaNeo Foundations Foundations.RSAHashUnitMachine

theorem Foundations.RSAHashUnitMachine.costed_sampling (W T : ℕ) (hw : 0<W) : (machine W T).cost ≤ budget W T := by
  sorry
