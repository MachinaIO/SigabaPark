import Definitions.Def_Foundations_SigChallengeIDHostExecution

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDFirstWitnessTape (retain savedWord)
open SigChallengeIDHostInvariant (setup input finish)
open SigChallengeIDHostDriver (driver ports)
open SigChallengeIDPhysicalHost (family)
open SigChallengeIDFinishPrimitive (entry)
open SigChallengeIDHostExecution

theorem solution {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L R V N : ℕ)
    (A : Machine 5) (x : W) (u : U) (hx : x.length≤V)
    (hk : (encodeTuple [pw,SigChallengeIDBootstrap.key weak x]).length≤R) (hb : AcceptBound O N) :
    (machine weak pw n L R V N A).runWith O x u =
      (A.runWith (session O weak n L) (encodeTuple [pw,SigChallengeIDBootstrap.key weak x])
        (initial (SigChallengeIDBootstrap.key weak x),u)).map fun r => (savedWord r.2.1.saved,r.2.2) := by
  exact SigChallengeIDHostExecution.run O weak pw n L R V N A x u hx hk hb
