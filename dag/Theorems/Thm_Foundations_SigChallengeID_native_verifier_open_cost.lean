import Definitions.Def_Foundations_SigChallengeIDVerifierOpenPort

open Foundations SigabaNeo SigChallengeIDVerifierOpenPort

theorem Foundations.SigChallengeID.native_verifier_open_cost
    (ops : ℕ) (weak : Bool) (n B T : ℕ) :
    let count := 120*(n+B+3)
    (routine ops weak n B T).time≤RejectionForward.work count T ∧
      Fintype.card (routine ops weak n B T).State≤60*count := by
  sorry
