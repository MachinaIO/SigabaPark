import Definitions.Def_Foundations_VerificationSignHistory

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open VerificationReplay (W Signed)
open VerificationDenyTape (pair history)
open RejectionForward (prepare staged ports)
open Foundations.VerificationSignHistory

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (T L B : ℕ) (q : W) (s : Signed)
    (hq : q.length≤T) (hs : (history s).length≤B) (ht : ∀ u,∀ z ∈ (O (0,q) u).support,z.1.length≤L) :
    Relay.FwdRuns O (handler T L B) (Inline.layout (m:=3) q [] (history s))
      (fun u => (O (0,q) u).map fun z => (Inline.layout q z.1 (history ((q,z.1)::s)),z.2)) := by
  exact Foundations.VerificationSignHistory.law O T L B q s hq hs ht
