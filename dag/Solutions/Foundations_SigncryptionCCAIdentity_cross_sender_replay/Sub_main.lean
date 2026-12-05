import Definitions.Def_Foundations_SigncryptionCCAIdentity

open Foundations Foundations.SigncryptionCCAIdentity SigabaNeo Cslib

theorem solution {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support)
    (A : ProbOracleComp (fun _ : Q => W) α) :
    ProbOracleComp.runWith (physical p I sid b pk sk) A []=
      ProbOracleComp.runWith (bySender p I sid b pk sk) A [] := by
  exact Foundations.SigncryptionCCAIdentity.adaptive p I sid b pk sk correct hk A
