import Definitions.Def_Foundations_Impl_GenericThresholdDec_MessageDomain
import Definitions.Def_Foundations_CPACipher

open SigabaNeo Foundations Threshold GenericThresholdDec
open GenericThresholdSig (Word iid_support)

theorem Foundations.GenericThresholdDec.correct_on_messages (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (I : Impl ThresholdDec.sig) (h : Laws p b S E I)
    (hpke : PKE.Correct b E) (hss : SharingCorrectOnMessages p S) :
    ThresholdDec.Correct p I := by
  sorry
