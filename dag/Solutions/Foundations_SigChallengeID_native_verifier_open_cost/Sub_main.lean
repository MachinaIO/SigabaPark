import Definitions.Def_Foundations_SigChallengeIDVerifierOpenPort

open Foundations SigabaNeo SigChallengeIDVerifierOpenPort

theorem solution
    (ops : ℕ) (weak : Bool) (n B T : ℕ) :
    let count := 120*(n+B+3)
    (routine ops weak n B T).time≤RejectionForward.work count T ∧
      Fintype.card (routine ops weak n B T).State≤60*count := by
  exact SigChallengeIDVerifierOpenPort.resources ops weak n B T
