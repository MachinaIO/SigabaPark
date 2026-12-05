import Definitions.Def_Foundations_SigChallengeIDSigningRelay

open Foundations
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDSlotOpening (bank)
open SigChallengeIDSigningRelay

theorem solution
    (p : MAC.Params) (J : Impl MAC.sig) (k c st : W) (n B : ℕ)
    (hc : c.length=n) (hm : n∈p.msgLens) (ht : st.length≤B) :
    let L := (J.machine MAC.Alg.sign).time
    Relay.FwdRuns (MAC.vqOracle p J k) (ThresholdForwardCall.routine MAC.signOp n L B) (bank c [] st)
      (fun u => (MAC.sign p J k c).map fun z => (bank c z st,(u.1++[(c,z)],u.2))) := by
  exact SigChallengeIDSigningRelay.mac p J k c st n B hc hm ht
