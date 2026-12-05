import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Cslib Foundations.SigChallengeID
open SigabaNeo.Tape.Prog
set_option maxRecDepth 2048

theorem Foundations.SigChallengeID.honest_correct
    (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n ∈ q.msgLens) (hc : Signature.Correct q J) :
    let N := limit p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
      (J.machine Signature.Alg.sign).time
    ID.Correct p (asymmetric p q J n N) := by
  sorry
