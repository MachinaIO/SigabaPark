import Definitions.Def_Foundations_VerificationSelectedPort

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W Signed)
open VerificationDenyTape (history pair)
open VerificationCapture (Cursor wire)
open MACChallengeIDLocalJournalTape (staged unpack pack unpack_run pack_run inside)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
open Foundations.VerificationSelectedPort

theorem solution (p : MAC.Params) (T N B C D : ℕ) :
    let P := program p T N B C
    (routine p T N B C D).time=P.pcount*(2*(D+P.pcount)+5) ∧
      Fintype.card (routine p T N B C D).State≤60*P.pcount := by
  exact Foundations.VerificationSelectedPort.resources p T N B C D
