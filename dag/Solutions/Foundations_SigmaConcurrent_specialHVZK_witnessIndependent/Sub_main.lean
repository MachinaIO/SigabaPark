import Definitions.Def_Foundations_SigmaConcurrent

open Foundations SigabaNeo

theorem solution
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialHVZK R p I) : SigmaProtocol.WitnessIndependent R p I := by
  intro A y x x' hx hx'
  exact SigmaConcurrent.run_eq p I x y hs x' hx hx' (A.machine.runOracle A.time
    (encodeTuple [SigmaProtocol.paramsWord R p, R.encY y])) [] (by simp)
