import Definitions.Def_Foundations_SealedTagTrialDriver

open Foundations
open SigabaNeo Cslib Turing EtMR
open SealedTagOneSignature (History W candidate)
open SealedTagAppendTape (state)
open SealedTagTrialPorts (Params host)
open Foundations.SealedTagTrialDriver

theorem solution {σ : Type} (p : MAC.Params) (A : Machine 1) (R v n t j : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a := config p A R v n t j
    (machine p A R v n t j).runWith O x u =
      (A.runWith (encryption a O) x ([],u)).map fun z => (candidate n t z.1 z.2.1,z.2.2) := by
  exact SealedTagTrialDriver.run p A R v n t j O x u
