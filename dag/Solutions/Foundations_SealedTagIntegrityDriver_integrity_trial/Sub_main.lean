import Definitions.Def_Foundations_SealedTagIntegrityDriver

open Foundations
open SigabaNeo Cslib Turing Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire)
open SealedTagAppendTape (state)
open SealedTagPadExchange (Params)
open SealedTagPadDriver (width Inv config)
open Foundations.SealedTagIntegrityDriver

theorem solution {σ : Type} (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a := config p I k v n (core A).time
    (machine p I k v n t A).runWith O x u=
      ((A.runWith (SealedTagPadDriver.joint a O) x ([],u)).bind (fun z => last a t O z.1 z.2)).map (fun z => (z.1,z.2.2)) := by
  exact SealedTagIntegrityDriver.run p I k v n t A O x u
