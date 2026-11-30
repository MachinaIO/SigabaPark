import Definitions.Def_Foundations_SigChallengeIDRespondPrimitive

/-! # Native signing calls with their actual journals

The single-channel and verification-query challengers use the same compiled
forwarding program on an enabled challenge. Its reply budget is the actual
signing machine clock, and is sufficient for every response in support.
-/
namespace Foundations.SigChallengeIDSigningRelay
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
open SigChallengeIDSlotOpening (bank)

theorem sig_len (p : Signature.Params) (J : Impl Signature.sig) (sk c z : W) (h : z∈(Signature.sign p J sk c).support) :
    z.length≤(J.machine Signature.Alg.sign).time := by
  rw [Signature.sign,Glue.out1_eq_map J Signature.Alg.sign rfl] at h
  exact SigChallengeID.output_size _ _ _ h

theorem mac_len (p : MAC.Params) (J : Impl MAC.sig) (k c z : W) (h : z∈(MAC.sign p J k c).support) :
    z.length≤(J.machine MAC.Alg.sign).time := by
  rw [MAC.sign,Glue.out1_eq_map J MAC.Alg.sign rfl] at h
  exact SigChallengeID.output_size _ _ _ h

theorem sig (p : Signature.Params) (J : Impl Signature.sig) (sk c st : W) (n B : ℕ)
    (hc : c.length=n) (hm : n∈p.msgLens) (ht : st.length≤B) :
    let L := (J.machine Signature.Alg.sign).time
    Relay.FwdRuns (Signature.signOracle p J none sk) (ThresholdForwardCall.routine 0 n L B) (bank c [] st)
      (fun log => (Signature.sign p J sk c).map fun z => (bank c z st,log++[(c,z)])) := by
  intro L
  have physical := ThresholdForwardCall.runs (Signature.signOracle p J none sk) 0 n L B c st hc.le ht
  have eq (log : History) : ((Signature.signOracle p J none sk) (0,c) log).map
      (fun y => (bank c (y.1.take L) st,y.2)) = (Signature.sign p J sk c).map
        (fun z => (bank c z st,log++[(c,z)])) := by
    have m : Signature.IsMsg p c := show c.length∈p.msgLens by rwa [hc]
    simp only [Signature.signOracle,m,Option.all_none,and_self,ite_true,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro z hz;have fit : z.length≤L := sig_len p J sk c z hz;simp [Function.comp_apply,List.take_of_length_le fit]
  convert physical using 1
  exact funext (fun log => (eq log).symm)

theorem mac (p : MAC.Params) (J : Impl MAC.sig) (k c st : W) (n B : ℕ)
    (hc : c.length=n) (hm : n∈p.msgLens) (ht : st.length≤B) :
    let L := (J.machine MAC.Alg.sign).time
    Relay.FwdRuns (MAC.vqOracle p J k) (ThresholdForwardCall.routine MAC.signOp n L B) (bank c [] st)
      (fun u => (MAC.sign p J k c).map fun z => (bank c z st,(u.1++[(c,z)],u.2))) := by
  intro L
  have physical := ThresholdForwardCall.runs (MAC.vqOracle p J k) MAC.signOp n L B c st hc.le ht
  have eq (u : History × Bool) : ((MAC.vqOracle p J k) (MAC.signOp,c) u).map
      (fun y => (bank c (y.1.take L) st,y.2)) = (MAC.sign p J k c).map
        (fun z => (bank c z st,(u.1++[(c,z)],u.2))) := by
    have m : MAC.IsMsg p c := show c.length∈p.msgLens by rwa [hc]
    simp only [MAC.vqOracle,m,ite_true,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro z hz;have fit : z.length≤L := mac_len p J k c z hz;simp [Function.comp_apply,List.take_of_length_le fit]
  convert physical using 1
  exact funext (fun u => (eq u).symm)

end Foundations.SigChallengeIDSigningRelay
