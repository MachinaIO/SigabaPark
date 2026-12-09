import Definitions.Def_Foundations_ThresholdSignatureReduction

open SigabaNeo Foundations GenericThresholdSig GenericThresholdSig.SecurityTrace

theorem solution : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig), b.msgLens = p.msgLens → ∀ (A : Machine 2) (j : ℕ), j ∈ Finset.Icc 1 p.n → ∃ R : Machine 1,
      Simulates p b S (implementation p b S) (Signature.cost S) A j R ∧
        R.cost ≤ K * (simulationSize p b S + A.cost)^d := by
  exact ThresholdSignatureBudget.uniform
