import Definitions.Def_Foundations_Impl_RSAHashUnitCost

open SigabaNeo Foundations Foundations.RSAHashUnitMachine

theorem solution (W T : ℕ) (hw : 0<W) : (machine W T).cost ≤ budget W T := by
  exact cost W T hw
