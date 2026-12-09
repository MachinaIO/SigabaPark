import Definitions.Def_Foundations_SigChallengeIDPacketDispatch

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row journal row)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDJournalFrame (outer staged word)
open SigChallengeIDPacketRetirement
open SigChallengeIDPacketDispatch

theorem solution (ver p t : Bool) (B n : ℕ) (q vk saved : W) (rs : List Row) (ps : List (Option W))
    (hq : q.length≤B) (hv : vk.length≤B) (hs : saved.length≤B) (hp : ps.length≤B)
    (hj : (journal rs).length+1≤B) (h : SigChallengeIDVerifierRetire.good n rs) :
    let out := result ver p q rs ps
    (dispatch ver n B).run (initial q (word p t vk saved (journal rs) (bits ps)))=
      halves (outer q out.token (word p t vk saved (journal out.rows) (bits out.provers))) (spare out.payload) := by
  exact SigChallengeIDPacketDispatch.law ver p t B n q vk saved rs ps hq hv hs hp hj h
