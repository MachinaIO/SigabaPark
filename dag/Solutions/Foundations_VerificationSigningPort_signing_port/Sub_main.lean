import Definitions.Def_Foundations_VerificationSigningPort

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationDenyTape (history pair)
open VerificationSigningPacket
open MACChallengeIDLocalJournalTape (staged unpack pack)
open VerificationSigningGate (mid allowed)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
open Foundations.VerificationSigningPort

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (T L C D : ℕ)
    (q log : W) (v : Cursor) (hq : q.length≤T) (hl : log.length≤C) (hv : (wire v).length≤C)
    (hn : (wire (VerificationCapture.step v true q)).length≤C) (hd : (frame (wire v)++log).length≤D)
    (size : ∀ u,∀ z∈(O (0,dest p q v) u).support,z.1.length≤L)
    (fits : ∀ u,∀ z∈(O (0,dest p q v) u).support,(next p q z.1 log v).length≤C) :
    Relay.FwdRuns O (routine p T L C D) (outer q [] (frame (wire v)++log))
      (fun u => (O (0,dest p q v) u).map fun z =>
        (outer q (reply p q z.1 v) (frame (wire (VerificationCapture.step v true q))++next p q z.1 log v),z.2)) := by
  exact Foundations.VerificationSigningPort.native O p T L C D q log v hq hl hv hn hd size fits
