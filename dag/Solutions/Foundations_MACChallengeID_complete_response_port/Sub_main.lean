import Definitions.Def_Foundations_SigChallengeIDResponseCalls

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDVerifierJournal (journal)
open SigChallengeIDVerifierOpenPort (packet)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDResponsePort (port)
open SigChallengeIDJournalFrame (word)
open SigChallengeIDResponseCalls

theorem solution (p : MAC.Params) (J : Impl MAC.sig) (k vk saved q : W) (s : ID.GameState) (n B : ℕ)
    (hn : n∈p.msgLens) (hq : q.length≤B) (hs : (packet vk saved s).length≤B) (good : SigChallengeIDVerifierRetire.good n s.verifiers) :
    let out := result false s.impersonating q s.verifiers s.provers
    let st := word s.impersonating (SigChallengeIDVerifierOpenPort.spent s) vk saved (journal out.rows) (bits out.provers)
    Relay.FwdRuns (MAC.vqOracle p J k) (port MAC.signOp n (J.machine MAC.Alg.sign).time B)
      (Inline.layout q [] (packet vk saved s)) (fun u =>
      if hd out.token && decide (out.payload.length=n) then (MAC.sign p J k out.payload).map
        (fun z => (Inline.layout q z st,(u.1++[(out.payload,z)],u.2)))
      else PMF.pure (Inline.layout q [] st,u)) := by
  exact SigChallengeIDResponseCalls.mac p J k vk saved q s n B hn hq hs good
