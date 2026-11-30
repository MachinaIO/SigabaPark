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

theorem solution (p : Signature.Params) (J : Impl Signature.sig) (sk vk saved q : W)
    (s : ID.GameState) (n B : ℕ) (hn : n∈p.msgLens) (hq : q.length≤B) (hs : (packet vk saved s).length≤B)
    (good : SigChallengeIDVerifierRetire.good n s.verifiers) :
    let out := result false s.impersonating q s.verifiers s.provers
    let st := word s.impersonating (SigChallengeIDVerifierOpenPort.spent s) vk saved (journal out.rows) (bits out.provers)
    Relay.FwdRuns (Signature.signOracle p J none sk) (port 0 n (J.machine Signature.Alg.sign).time B)
      (Inline.layout q [] (packet vk saved s)) (fun log =>
      if hd out.token && decide (out.payload.length=n) then (Signature.sign p J sk out.payload).map
        (fun z => (Inline.layout q z st,log++[(out.payload,z)]))
      else PMF.pure (Inline.layout q [] st,log)) := by
  exact SigChallengeIDResponseCalls.signature p J sk vk saved q s n B hn hq hs good
