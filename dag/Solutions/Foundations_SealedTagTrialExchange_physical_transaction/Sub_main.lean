import Definitions.Def_Foundations_SealedTagTrialExchange

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state)
open Foundations.SealedTagTrialExchange

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (M : Machine) (T R S v n t H j : ℕ)
    (hp hs) (m : W) (rs : History) (hm : m.length≤T) (hst : (state rs).length≤S) :
    Relay.FwdRuns O (handler p M T R S v n t H j hp hs) (Inline.layout m [] (state rs))
      (fun u => (O (0,SealedTagTrialRequest.request p j (SealedTagTrialCap.message p H m rs) rs) u).bind fun z =>
        (result p v n t j R (SealedTagTrialCap.message p H m rs) rs z.1).map fun r => (Inline.layout m r.1 (state r.2),z.2)) := by
  exact SealedTagTrialExchange.transaction O p M T R S v n t H j hp hs m rs hm hst
