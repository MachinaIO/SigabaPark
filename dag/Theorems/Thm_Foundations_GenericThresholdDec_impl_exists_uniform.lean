import Definitions.Def_Foundations_Impl_GenericThresholdDec

open SigabaNeo Foundations GenericThresholdDec

theorem Foundations.GenericThresholdDec.impl_exists_uniform : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig),
    (∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z := words) (sp p) S m).support, ∀ i : Fin p.n,
        PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)])) →
    ∃ I : Impl ThresholdDec.sig, Laws p b S E I ∧
      ThresholdDec.cost p I ≤ K * (p.n + (ThresholdDec.paramsWord p).length +
        (PKE.paramsWord b).length + SecretSharing.cost S + PKE.cost E + 1)^d := by
  sorry
