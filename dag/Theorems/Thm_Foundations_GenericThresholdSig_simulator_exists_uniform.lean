import Definitions.Def_Foundations_Impl_GenericThresholdSig_SecurityBound

open SigabaNeo Foundations GenericThresholdSig GenericThresholdSig.SecurityTrace

theorem Foundations.GenericThresholdSig.simulator_exists_uniform : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig), b.msgLens = p.msgLens → ∀ (A : Machine 2) (j : ℕ), j ∈ Finset.Icc 1 p.n → ∃ R : Machine 1,
      Simulates p b S (implementation p b S) (Signature.cost S) A j R ∧
        R.cost ≤ K * (simulationSize p b S + A.cost)^d := by
  sorry
