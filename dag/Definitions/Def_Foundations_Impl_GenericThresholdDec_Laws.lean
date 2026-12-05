import Definitions.Def_Foundations_Impl_GenericThresholdDec_ReconstructLaw

/-! # Implementation laws of the generic threshold decryption machines -/
namespace Foundations.GenericThresholdDec
open SigabaNeo
open GenericThresholdSig (Word Key iid_support)

theorem implementation_laws (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support, ∀ i : Fin p.n, PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)])) :
    Laws p b S E (implementation p b S E) := by
  exact assemble p b S E (implementation p b S E) (setup_law p b S E) domain
    (encryption_law p b S E) (decryption_law p b S E) (combine_law p b S E)

end Foundations.GenericThresholdDec
