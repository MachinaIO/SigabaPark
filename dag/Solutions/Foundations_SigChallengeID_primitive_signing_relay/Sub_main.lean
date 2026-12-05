import Definitions.Def_Foundations_SigChallengeIDSigningRelay

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDSlotOpening (bank)
open SigChallengeIDSigningRelay

theorem solution
    (p : Signature.Params) (J : Impl Signature.sig) (sk c st : W) (n B : ℕ)
    (hc : c.length=n) (hm : n∈p.msgLens) (ht : st.length≤B) :
    let L := (J.machine Signature.Alg.sign).time
    Relay.FwdRuns (Signature.signOracle p J none sk) (ThresholdForwardCall.routine 0 n L B) (bank c [] st)
      (fun log => (Signature.sign p J sk c).map fun z => (bank c z st,log++[(c,z)])) := by
  exact SigChallengeIDSigningRelay.sig p J sk c st n B hc hm ht
