import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Cslib Foundations.SigChallengeID
open SigabaNeo.Tape.Prog
set_option maxRecDepth 2048

theorem Foundations.MACChallengeID.honest_correct
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n ∈ q.msgLens)
    (hc : MAC.Correct q J) :
    let N := limit p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ID.Correct p (symmetric p q J n N) := by
  sorry
