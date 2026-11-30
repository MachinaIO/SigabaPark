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

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (T N B C D : ℕ)
    (v : Cursor) (q : W) (s : Signed) (hq : q.length≤T) (hs : s.length≤N) (hw : ∀ z∈s,(pair z).length<B)
    (hv : (wire v).length≤C) (hn : (wire (VerificationCapture.step v false q)).length≤C)
    (hl : (history s).length≤C) (qd : q.length≤D) (capacity : (frame (wire v)++history s).length≤D) :
    Relay.FwdRuns O (routine p T N B C D) (outer q [] (frame (wire v)++history s))
      (fun u => PMF.pure (outer q (answer p q s v) (frame (wire (VerificationCapture.step v false q))++history s),u)) := by
  exact Foundations.VerificationSelectedPort.native O p T N B C D v q s hq hs hw hv hn hl qd capacity
