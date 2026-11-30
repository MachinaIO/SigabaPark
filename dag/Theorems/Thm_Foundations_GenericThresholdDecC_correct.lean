import Definitions.Def_Foundations_Impl_GenericThresholdDecC_GuardedLaws
import Definitions.Def_Foundations_Impl_GenericThresholdDec_MessageDomain

open SigabaNeo Foundations Threshold GenericThresholdDec
open GenericThresholdSig (Word iid_support)

theorem Foundations.GenericThresholdDecC.correct (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (hpke₀ : PKE.Correct b E) (hss : SharingCorrectOnMessages p S)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support, ∀ i : Fin p.n,
        PKE.IsMsg b (encodeTuple [d,share p.n w (i+1)])) :
    ThresholdDec.Correct p (GenericThresholdDecC.implementation p b S E) := by
  sorry
