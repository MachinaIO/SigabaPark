import Definitions.Def_Foundations_VerificationSelectorLocal

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W)
open VerificationCapture (Cursor wire)
open VerificationSelectorExit (value)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
open Foundations.VerificationSelectorLocal

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (b : Bool) (R C D : ℕ)
    (v : Cursor) (q log : W) (hv : (wire v).length≤C) (hl : log.length≤C)
    (qd : q.length≤D) (capacity : (frame (wire v)++log).length≤D) :
    Relay.FwdRuns O (routine b R C D) (outer q [] (frame (wire v)++log))
      (fun u => PMF.pure (outer q (if b then (value v).take R else []) (frame (wire v)++log),u)) := by
  exact Foundations.VerificationSelectorLocal.native O b R C D v q log hv hl qd capacity
