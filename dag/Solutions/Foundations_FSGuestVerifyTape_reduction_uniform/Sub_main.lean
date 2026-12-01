import Definitions.Def_Foundations_FSGuestVerifyTape

open Foundations
open Classical Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
open Foundations.FSGuestVerifyTape

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)
    (t c z : Word) :
    (FSGuestVerifyTape.machine (I.machine Alg.verify)).run (encodeTuple [paramsWord R p,R.encY y,t,c,z]) =
      PMF.pure (if Accepting p I y t c z then encBit true else encBit false) := by
  apply FSGuestVerifyTape.law <;> assumption
