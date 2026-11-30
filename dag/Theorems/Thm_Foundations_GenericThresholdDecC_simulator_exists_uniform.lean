import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Transfer

open SigabaNeo Foundations GenericThresholdDecC GenericThresholdDecC.Hybrid

theorem Foundations.GenericThresholdDecC.simulator_exists_uniform : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ) (hcor : PKE.Correct b E)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S m).support,
        ∀ i : Fin p.n, PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)])),
    ∀ (A : Machine 3) (bit : Bool) (r : ℕ), r < p.n → ∃ R : Machine 2,
      Simulates p b S E k A bit r R ∧ R.cost ≤ K*(simulationSize p b S E k + A.cost)^d := by
  sorry
