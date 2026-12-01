import Definitions.Def_Foundations_SigChallengeIDNativeCorrect

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigChallengeID SigChallengeIDActiveCalls
open SigChallengeIDGuard (W)
open SigChallengeIDNativeCorrect

theorem solution (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n ∈ q.msgLens)
    (hc : MAC.Correct q J) :
    ID.Correct p (SigChallengeIDActiveCalls.mac p q J n) := by
  exact SigChallengeIDNativeCorrect.mac p q J n hn hc
