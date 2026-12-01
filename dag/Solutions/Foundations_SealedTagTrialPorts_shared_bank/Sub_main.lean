import Definitions.Def_Foundations_SealedTagTrialPorts

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog NonceRouteWorkspace EtMR
open SealedTagOneSignature (W History candidate)
open SealedTagAppendTape (state)
open SealedTagTrialSpace (Safe rowCap historyCap)
open Foundations.SealedTagTrialPorts

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (o : Fin 2) (q : W) (rs : History)
    (hq : q.length≤a.T) (hs : Safe a.H a.width a.n rs) :
    Relay.FwdRuns O (a.ports o) (Inline.layout q [] (state rs))
      (fun u => (host a O (o,q) (rs,u)).map fun z => (Inline.layout q z.1 (state z.2.1),z.2.2)) := by
  exact SealedTagTrialPorts.portLaw O a o q rs hq hs
