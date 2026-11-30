import Definitions.Def_Foundations_SigChallengeIDSharedOpenPorts

open Foundations SigabaNeo SigChallengeIDSharedOpenPorts

theorem Foundations.SigChallengeID.shared_prover_open_cost
    (ops T : ℕ) :
    let count := 40*(T+2)
    (prover ops T).time≤RejectionForward.work count T ∧ Fintype.card (prover ops T).State≤60*count := by
  sorry
