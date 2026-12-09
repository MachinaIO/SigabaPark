import Definitions.Def_Foundations_SigChallengeIDResponsePort
import Definitions.Def_Foundations_SigChallengeIDSigningRelay

/-! # Primitive signing journals for the full request and session packet -/
namespace Foundations.SigChallengeIDResponseCalls
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDVerifierJournal (journal)
open SigChallengeIDVerifierOpenPort (packet)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDResponsePort (port)
open SigChallengeIDJournalFrame (word)

theorem message {p : Bool} {q : W} {rs : List SigChallengeIDVerifierJournal.Row} {ps : List (Option W)} (n : ℕ)
    (h : hd (result false p q rs ps).token && decide ((result false p q rs ps).payload.length=n)) :
    (result false p q rs ps).payload.length=n := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem signature (p : Signature.Params) (J : Impl Signature.sig) (sk vk saved q : W)
    (s : ID.GameState) (n B : ℕ) (hn : n∈p.msgLens) (hq : q.length≤B) (hs : (packet vk saved s).length≤B)
    (good : SigChallengeIDVerifierRetire.good n s.verifiers) :
    let out := result false s.impersonating q s.verifiers s.provers
    let st := word s.impersonating (SigChallengeIDVerifierOpenPort.spent s) vk saved (journal out.rows) (bits out.provers)
    Relay.FwdRuns (Signature.signOracle p J none sk) (port 0 n (J.machine Signature.Alg.sign).time B)
      (Inline.layout q [] (packet vk saved s)) (fun log =>
      if hd out.token && decide (out.payload.length=n) then (Signature.sign p J sk out.payload).map
        (fun z => (Inline.layout q z st,log++[(out.payload,z)]))
      else PMF.pure (Inline.layout q [] st,log)) := by
  intro out st
  have native := SigChallengeIDResponsePort.runs (Signature.signOracle p J none sk) 0 s.impersonating
    (SigChallengeIDVerifierOpenPort.spent s) n (J.machine Signature.Alg.sign).time B q vk saved _ _ hq hs good
  convert native using 1 <;> try rfl
  funext log
  change _ = if hd out.token && decide (out.payload.length=n) then
    (Signature.signOracle p J none sk (0,out.payload) log).map (fun r => (Inline.layout q (r.1.take (J.machine Signature.Alg.sign).time) st,r.2))
    else PMF.pure (Inline.layout q [] st,log)
  split
  next yes =>
    have hm : Signature.IsMsg p out.payload := show out.payload.length∈p.msgLens by rw [message n yes];exact hn
    simp only [Signature.signOracle,hm,Option.all_none,and_self,ite_true,PMF.map_comp,yes]
    apply Probability.PMF.map_congr_on_support
    intro z hz
    simp [Function.comp_apply,List.take_of_length_le (SigChallengeIDSigningRelay.sig_len p J sk out.payload z hz)]
  next no => simp [no]

theorem mac (p : MAC.Params) (J : Impl MAC.sig) (k vk saved q : W) (s : ID.GameState) (n B : ℕ)
    (hn : n∈p.msgLens) (hq : q.length≤B) (hs : (packet vk saved s).length≤B) (good : SigChallengeIDVerifierRetire.good n s.verifiers) :
    let out := result false s.impersonating q s.verifiers s.provers
    let st := word s.impersonating (SigChallengeIDVerifierOpenPort.spent s) vk saved (journal out.rows) (bits out.provers)
    Relay.FwdRuns (MAC.vqOracle p J k) (port MAC.signOp n (J.machine MAC.Alg.sign).time B)
      (Inline.layout q [] (packet vk saved s)) (fun u =>
      if hd out.token && decide (out.payload.length=n) then (MAC.sign p J k out.payload).map
        (fun z => (Inline.layout q z st,(u.1++[(out.payload,z)],u.2)))
      else PMF.pure (Inline.layout q [] st,u)) := by
  intro out st
  have native := SigChallengeIDResponsePort.runs (MAC.vqOracle p J k) MAC.signOp s.impersonating
    (SigChallengeIDVerifierOpenPort.spent s) n (J.machine MAC.Alg.sign).time B q vk saved _ _ hq hs good
  convert native using 1 <;> try rfl
  funext u
  change _ = if hd out.token && decide (out.payload.length=n) then
    (MAC.vqOracle p J k (MAC.signOp,out.payload) u).map (fun r => (Inline.layout q (r.1.take (J.machine MAC.Alg.sign).time) st,r.2))
    else PMF.pure (Inline.layout q [] st,u)
  split
  next yes =>
    have hm : MAC.IsMsg p out.payload := show out.payload.length∈p.msgLens by rw [message n yes];exact hn
    simp only [MAC.vqOracle,hm,ite_true,PMF.map_comp,yes]
    apply Probability.PMF.map_congr_on_support
    intro z hz
    simp [Function.comp_apply,List.take_of_length_le (SigChallengeIDSigningRelay.mac_len p J k out.payload z hz)]
  next no => simp [no]

end Foundations.SigChallengeIDResponseCalls
