import Definitions.Def_Foundations_SealedTagFinalExchange

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire)
open SealedTagAppendTape (state publicLog)
open SealedTagPadExchange (Params)
open Foundations.SealedTagFinalExchange

theorem solution {σ : Type} (a : Params) (O : Fin 1 × W → StateT σ PMF W) (t : ℕ) (bank : Machine) (hp hn)
    (q : W) (rs : History) (hq : q.length≤a.T) (hs : (state rs).length≤a.S)
    (count : rs.length≤a.H) (each : ∀ r∈rs,(wire r).length≤SealedTagPadDriver.width a) :
    Relay.FwdRuns O (port a t bank hp hn) (Inline.layout q [] (state rs)) (fun u =>
      (O (0,GaloisRoundPacket.field q) u).bind fun z =>
        (SealedTagFinalDecision.verdict a.p a.I a.k a.v a.n t q (z.1.take a.n) (rs.map wire)).map
          (fun b => (Inline.layout q [b] (state []),z.2))) := by
  exact SealedTagFinalExchange.transaction a O t bank hp hn q rs hq hs count each
