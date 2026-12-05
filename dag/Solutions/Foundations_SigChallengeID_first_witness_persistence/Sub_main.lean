import Definitions.Def_Foundations_SigChallengeIDDecisionPacket

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (word outer)
open SigChallengeIDPacketRetirement (halves spare zero)
open SigChallengeIDVerifierJournal (row)
open SigChallengeIDFirstWitnessTape (extra savedWord retain)
open SigChallengeIDDecisionPacket

theorem solution (B : ℕ) (q vk rows live c z reply : W) (old : Option (W × W)) (p t attempt : Bool)
    (hv : vk.length≤B) (hs : (savedWord old).length≤B) (hj : rows.length+1≤B) (hl : live.length≤B)
    (hp : (encodeTuple [c,z]).length≤B) :
    let ok := reply==encBit true
    (program B).run (returned q (row (some (c,attempt))) (word p t vk (savedWord old) rows live) z reply)=
      halves (outer q (encBit ok) (word p t vk (savedWord (retain old attempt ok c z)) rows live)) zero := by
  exact SigChallengeIDDecisionPacket.valid_run B q vk rows live c z reply old p t attempt hv hs hj hl hp
