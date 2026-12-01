import Definitions.Def_Foundations_SealedTagPadDriver

open Foundations
open SigabaNeo Cslib Turing EtMR NonceRouteWorkspace
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state)
open SealedTagTrialSpace (Safe rowCap historyCap)
open SealedTagPadExchange (Params)
open Foundations.SealedTagPadDriver

theorem solution {σ : Type} (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a := config p I k v n A.time
    (machine p I k v n A).runWith O x u = (A.runWith (joint a O) x ([],u)).map fun r => (r.1,r.2.2) := by
  exact SealedTagPadDriver.online p I k v n A O x u
