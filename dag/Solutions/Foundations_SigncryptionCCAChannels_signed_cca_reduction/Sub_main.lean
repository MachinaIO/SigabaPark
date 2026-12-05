import Definitions.Def_Foundations_SigncryptionCCAChannels

open Foundations Foundations.SigncryptionCCAChannels SigabaNeo Cslib
open Foundations.EncryptThenSignIntegrity (Keys)

theorem solution {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support) (A : ProbOracleComp EncryptThenSignCCA.Reply α) :
    ProbOracleComp.runWith (PKE.ccaOracle p I false b pk sk) (reducer p K A) []=
      ProbOracleComp.runWith (channel p I K b pk sk) A [] := by
  exact Foundations.SigncryptionCCAChannels.adaptive p I K b pk sk correct hk A
