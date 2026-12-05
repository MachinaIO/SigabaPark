import Definitions.Def_Foundations_VerificationSelectorExit

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationDenyTape (history)
open VerificationCapture (Cursor wire)
open MACChallengeIDLocalJournalTape (staged unpack pack unpack_run pack_run)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
open Foundations.VerificationSelectorExit

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (C D : ℕ)
    (v : Cursor) (q log : W) (hv : (wire v).length≤C) (hl : log.length≤C)
    (qd : q.length≤D) (capacity : (frame (wire v)++log).length≤D) :
    Relay.FwdRuns O (routine C D) (outer q [] (frame (wire v)++log))
      (fun u => PMF.pure (outer q (value v) (frame (wire v)++log),u)) := by
  exact Foundations.VerificationSelectorExit.native O C D v q log hv hl qd capacity
