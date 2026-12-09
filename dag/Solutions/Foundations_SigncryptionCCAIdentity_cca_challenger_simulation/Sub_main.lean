import Definitions.Def_Foundations_SigncryptionCCAIdentity

open Foundations Foundations.SigncryptionCCAIdentity SigabaNeo Cslib

theorem solution {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (b : Bool) (pk sk : W)
    (correct : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support)
    (A : ProbOracleComp (fun _ : Q => W) α) :
    ProbOracleComp.runWith (PKE.ccaOracle p I false b pk sk) (ProbOracleComp.simulate (relay p sid) A) [] =
      ProbOracleComp.runWith (bySender p I sid b pk sk) A [] := by
  exact Foundations.SigncryptionCCAIdentity.challenger p I sid b pk sk correct hk A
