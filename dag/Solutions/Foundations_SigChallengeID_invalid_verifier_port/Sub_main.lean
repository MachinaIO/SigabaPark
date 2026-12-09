import Definitions.Def_Foundations_SigChallengeIDFinishPort

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer word)
open SigChallengeIDVerifierOpenPort (packet spent)
open SigChallengeIDPacketRetirement (halves spare zero)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDFirstWitnessTape (savedWord retain)
open SigChallengeIDFinishCost (pre post port limit budget)
open SigChallengeIDFinishPacket (ready)
open SigChallengeIDVerifierJournal (row journal)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDFinishPrimitive (entry)
open MRoutine (tIn tOut)
open SigChallengeIDFinishPort

theorem solution {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (op : Fin ops)
    (n B : ℕ) (q vk : W) (old : Option (W × W)) (s : ID.GameState)
    (hq : q.length≤B) (hw : (packet vk (savedWord old) s).length≤B)
    (h : SigChallengeIDVerifierRetire.good n s.verifiers) (he : entry q s=none) :
    let v := Inline.layout (m:=21) q [] (packet vk (savedWord old) s)
    Relay.FwdRuns O (port op n B) v (fun u => PMF.pure (v,u)) := by
  exact SigChallengeIDFinishPort.rejected O op n B q vk old s hq hw h he
