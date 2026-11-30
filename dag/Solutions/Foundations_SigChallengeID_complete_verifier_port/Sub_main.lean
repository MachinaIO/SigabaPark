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
    (n B : ℕ) (q vk : W) (old : Option (W × W)) (s : ID.GameState) (i : ℕ) (c z : W) (a : Bool)
    (hq : q.length≤B) (hw : (packet vk (savedWord old) s).length≤B)
    (h : SigChallengeIDVerifierRetire.good n s.verifiers) (he : entry q s=some (i,c,a,z)) :
    let rows := journal (s.verifiers.set i none)
    let ws (saved : Option (W × W)) := word s.impersonating (spent s) vk (savedWord saved) rows (bits s.provers)
    Relay.FwdRuns O (port op n B) (Inline.layout q [] (packet vk (savedWord old) s)) (fun u =>
      (O (op,encodeTuple [c,z]) u).map fun r => let ok := r.1==encBit true
        (Inline.layout q (encBit ok) (ws (retain old a ok c z)),r.2)) := by
  exact SigChallengeIDFinishPort.live O op n B q vk old s i c z a hq hw h he
