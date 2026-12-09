import Definitions.Def_Foundations_Impl_GenericThresholdSig

open SigabaNeo Foundations GenericThresholdSig

theorem Foundations.GenericThresholdSig.impl_exists_uniform : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig),
    b.msgLens = p.msgLens → ∃ I : Impl ThresholdSig.sig, ∃ bound : ℕ,
      Laws p b S I bound ∧ bound ≤ Signature.cost S + 1 ∧
      ThresholdSig.cost p I ≤ K * (p.n + (ThresholdSig.paramsWord p).length +
        (Signature.paramsWord b).length + Signature.cost S + 1)^d := by
  sorry
