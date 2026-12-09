import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Transfer

open SigabaNeo Foundations GenericThresholdDecC GenericThresholdDecC.Hybrid

theorem solution (K d : ℕ) (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ) (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k) (priv : SecretSharing.Secure (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S) (hbase : PKE.CCASecure b E)
    (sim : ∀ (A : Machine 3) (bit : Bool) (r : ℕ), r < p.n → ∃ R : Machine 2,
      Simulates p b S E k A bit r R ∧ R.cost ≤ K*(simulationSize p b S E k + A.cost)^d) (margin : 2^p.secBits*(2*p.n)^2*K*(simulationSize p b S E k+2^p.secBits)^d ≤ 2^b.secBits) :
    ThresholdDec.ADOnlyCCASecure p (implementation p b S E) := by
  exact Hybrid.secure_of_simulators K d p b S E k width priv hbase sim margin
