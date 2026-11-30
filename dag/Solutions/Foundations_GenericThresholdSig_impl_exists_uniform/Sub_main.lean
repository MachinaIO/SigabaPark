import Definitions.Def_Foundations_Impl_GenericThresholdSig_Machine

open SigabaNeo Foundations GenericThresholdSig

theorem solution : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig),
    b.msgLens = p.msgLens → ∃ I : Impl ThresholdSig.sig, ∃ bound : ℕ,
      Laws p b S I bound ∧ bound ≤ Signature.cost S + 1 ∧
      ThresholdSig.cost p I ≤ K * (p.n + (ThresholdSig.paramsWord p).length +
        (Signature.paramsWord b).length + Signature.cost S + 1)^d := by
  obtain ⟨K,d,h⟩ := implementation_cost
  exact ⟨K,d,fun p b S hmsg => ⟨implementation p b S, Signature.cost S,
    implementation_laws p b S hmsg, by omega, h p b S⟩⟩
