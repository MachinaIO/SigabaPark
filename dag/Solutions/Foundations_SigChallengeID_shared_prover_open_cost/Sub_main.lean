import Definitions.Def_Foundations_SigChallengeIDSharedOpenPorts

open Foundations SigabaNeo SigChallengeIDSharedOpenPorts

theorem solution
    (ops T : ℕ) :
    let count := 40*(T+2)
    (prover ops T).time≤RejectionForward.work count T ∧ Fintype.card (prover ops T).State≤60*count := by
  exact SigChallengeIDSharedOpenPorts.prover_cost ops T
