import Theorems.Thm_Foundations_GenericThresholdDecC_simulator_exists_uniform


open SigabaNeo Foundations GenericThresholdDecC GenericThresholdDecC.Hybrid

theorem solution : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ) (hcor : PKE.Correct b E)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S m).support,
        ∀ i : Fin p.n, PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)])) (priv : SecretSharing.Secure (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S),
    PKE.CCASecure b E → 2^p.secBits*(2*p.n)^2*K*(simulationSize p b S E k+2^p.secBits)^d ≤ 2^b.secBits →
    ThresholdDec.ADOnlyCCASecure p (implementation p b S E) := by
  obtain ⟨K,d,h⟩ := GenericThresholdDecC.simulator_exists_uniform
  refine ⟨K,d,?_⟩
  intro p b S E k correct width domain priv secure margin
  exact Hybrid.secure_of_simulators K d p b S E k width priv secure
    (h p b S E k correct width domain) margin
