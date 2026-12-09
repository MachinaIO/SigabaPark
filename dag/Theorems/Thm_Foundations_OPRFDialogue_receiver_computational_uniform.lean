import Definitions.Def_Foundations_OPRFAdaptive

open SigabaNeo Cslib Foundations Foundations.OPRFDialogue Foundations.AdaptiveOTSessions Foundations.OTProtocolSessions Foundations.OTMaliciousSender

/-- The adaptive malicious receiver view is computationally simulated with a uniform polynomial suffix-test cost, and the simulator makes at most one ideal query per session. -/
theorem Foundations.OPRFDialogue.receiver_computational_uniform : ∃ K e : ℕ,∀ (s : ℕ) (i : Instance) {n : ℕ} (sim : ReceiverSimulator n)
    (get : Fin n → Word), bounded i → sim.next.time≤ i.B →
    (∀ x : Word,x.length≤ i.B → ∀ D : Machine, IndistBits s D.cost
      (D.acceptProb (localReal i x)) (D.acceptProb ((idealStep sim get x).map Prod.fst))) →
    ∀ x : Word,x.length≤ i.B →
    |i.test.acceptProb (sessions (localReal i) i.sessions x)-
      i.test.acceptProb ((logged sim get i.sessions x).map Prod.fst)| ≤
      i.sessions*Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s) ∧
    ∀ z∈(logged sim get i.sessions x).support,z.2.length≤ i.sessions := by
  sorry
