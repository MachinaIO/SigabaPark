import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Uniform

open SigabaNeo Foundations

theorem solution : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig),
    ThresholdDec.cost p (GenericThresholdDecC.implementation p b S E) ≤ K*(GenericThresholdDec.Bounds.size p b S E)^d := by
  exact GenericThresholdDecC.implementation_cost
