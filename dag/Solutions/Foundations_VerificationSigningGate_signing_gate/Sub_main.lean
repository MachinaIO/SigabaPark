import Definitions.Def_Foundations_VerificationSigningGate

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W)
open VerificationCapture (Cursor wire)
open MACChallengeIDLocalJournalTape (staged)
open Foundations.VerificationSigningGate

theorem solution (p : MAC.Params) (T : ℕ) (q log : W) (v : Cursor) (hq : q.length≤T) :
    (gate p.msgLens T).run (staged q [] (wire v) log)=mid q log v p := by
  exact Foundations.VerificationSigningGate.law p T q log v hq
