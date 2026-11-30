import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Cslib Foundations.SigChallengeID
open SigabaNeo.Tape.Prog
set_option maxRecDepth 2048

theorem solution
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n ∈ q.msgLens) (hc : Signature.Correct q J) :
    let N := limit p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
      (J.machine Signature.Alg.sign).time
    ID.Correct p (asymmetric p q J n N) := by
  intro N
  apply correct_from_auth p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
    ((GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl)
    (Signature.keyGen q J) (sig_gen p q J n N) (sig_sizes q J)
  intro k hk
  intro c hcl z hz b hb
  have hc' := hc k hk c (show Signature.IsMsg q c from (show c.length ∈ q.msgLens by rwa [hcl]))
  have hS : z ∈ (Signature.sign q J k.2 c).support := by
    rw [Signature.sign,Glue.out1_eq_map _ _ rfl]; exact hz
  have hV : b ∈ (Signature.verify q J k.1 c z).support := by
    rw [Signature.verify,Glue.out1_eq_map _ _ rfl]; exact hb
  have hm : b ∈ (Signature.verifyLaw q J k.1 k.2 c).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨z,hS,hV⟩
  rwa [(PMF.apply_eq_one_iff ..).mp hc', Set.mem_singleton_iff] at hm
