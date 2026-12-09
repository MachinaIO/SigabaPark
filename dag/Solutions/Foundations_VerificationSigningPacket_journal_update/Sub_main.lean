import Definitions.Def_Foundations_VerificationSigningPacket

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationDenyTape (history pair)
open MACChallengeIDLocalJournalTape (staged unpack unpack_run pack pack_run)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
open VerificationSigningGate (allowed mid gate)
open Foundations.VerificationSigningPacket

theorem solution (p : MAC.Params) (T L C : ℕ) (q t log : W) (v : Cursor) (hq : q.length≤T) (ht : t.length≤L)
    (hl : log.length≤C) (hs : (next p q t log v).length≤C) (hv : (wire (VerificationCapture.step v true q)).length≤C) :
    (post T L C).run (Function.update (pending p q log v L) 3 t)=
      outer q (reply p q t v) (frame (wire (VerificationCapture.step v true q))++next p q t log v) := by
  exact Foundations.VerificationSigningPacket.save p T L C q t log v hq ht hl hs hv
