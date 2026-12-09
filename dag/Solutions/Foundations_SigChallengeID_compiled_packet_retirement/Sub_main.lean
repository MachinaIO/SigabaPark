import Definitions.Def_Foundations_SigChallengeIDDispatchPort

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer word)
open SigChallengeIDVerifierJournal (Row journal)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDPacketRetirement (halves spare initial dispatch)
open SigChallengeIDDispatchCost (shape count routine)
open SigChallengeIDDispatchPort

theorem solution {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (ver p t : Bool) (B n : ℕ) (q vk saved : W) (rs : List Row) (ps : List (Option W))
    (hq : q.length≤B) (hw : (word p t vk saved (journal rs) (bits ps)).length≤B)
    (good : SigChallengeIDVerifierRetire.good n rs) :
    let out := SigChallengeIDPacketDispatch.result ver p q rs ps
    Relay.FwdRuns O (routine ops ver n B) (Inline.layout q [] (word p t vk saved (journal rs) (bits ps)))
      (fun u => PMF.pure (halves (outer q out.token (word p t vk saved (journal out.rows) (bits out.provers))) (spare out.payload),u)) := by
  exact SigChallengeIDDispatchPort.runs O ver p t B n q vk saved rs ps hq hw good
