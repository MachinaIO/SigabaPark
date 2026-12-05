import Definitions.Def_Foundations_SealedTagPadExchange

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire record)
open SealedTagAppendTape (state)
open Foundations.SealedTagPadExchange

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (M : Machine) (hp hn)
    (m : W) (rs : History) (hm : m.length≤a.T) (hs : (state rs).length≤a.S) :
    let msg := SealedTagTrialCap.message a.p a.H m rs
    Relay.FwdRuns O (a.handler M hp hn) (Inline.layout m [] (state rs))
      (fun u => (uniformWord a.v).bind fun iv => (O (0,iv) u).bind fun z =>
        (SealedTagPadResponse.outcome a.p a.I a.k (z.1.take a.n) iv msg rs).map (fun r => (Inline.layout m r.1 (state r.2),z.2))) := by
  exact SealedTagPadExchange.transaction O a M hp hn m rs hm hs
