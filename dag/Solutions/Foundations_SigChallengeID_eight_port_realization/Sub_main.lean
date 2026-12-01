import Definitions.Def_Foundations_SigChallengeIDPhysicalHost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDFirstWitnessTape (savedWord)
open SigChallengeIDVerifierOpenPort (packet spent)
open SigChallengeIDVerifierJournal (journal)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDHostInvariant (setup input finish)
open SigChallengeIDBank (six twelve layout)
open SigChallengeIDHostFamily (extend localPort)
open SigChallengeIDPhysicalHost

theorem solution {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L T j : ℕ)
    (i : Fin 8) (q : W) (s : State) (hq : q.length≤T) (hs : Inv T n (j+1) s) :
    let B := packetCap T n
    Relay.FwdRuns O (family weak pw n L B i) (Inline.layout q [] (enc s)) (fun u =>
      ((SigChallengeIDHostDriver.ports (setup weak) (input pw) (session O weak n L) finish) (i,q) (s,u)).map
        fun r => (Inline.layout q r.1 (enc r.2.1),r.2.2)) := by
  exact SigChallengeIDPhysicalHost.physical O weak pw n L T j i q s hq hs
