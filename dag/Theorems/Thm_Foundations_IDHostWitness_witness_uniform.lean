import Definitions.Def_Foundations_IDHostWitness

open SigabaNeo Foundations Foundations.IDHostWitness Foundations.SigmaProtocol

/-- Uniform compilation and exact witness extraction on every successful named fork. -/
theorem Foundations.IDHostWitness.witness_uniform : ∃ K d : ℕ,∀ (A : Machine 1) r h L (J : Impl sig), (IDHostRandom.machine (build A r h L J)).cost≤K*(A.cost+r+h+L+(J.machine Alg.extract).cost+1)^d := by
  sorry
