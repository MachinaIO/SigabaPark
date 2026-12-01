import Definitions.Def_Foundations_SigChallengeIDNativeCorrect

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigChallengeID SigChallengeIDActiveCalls
open SigChallengeIDGuard (W)
open SigChallengeIDNativeCorrect

theorem solution (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n ∈ q.msgLens) (hc : Signature.Correct q J) :
    ID.Correct p (SigChallengeIDActiveCalls.signature p q J n) := by
  exact SigChallengeIDNativeCorrect.signature p q J n hn hc
