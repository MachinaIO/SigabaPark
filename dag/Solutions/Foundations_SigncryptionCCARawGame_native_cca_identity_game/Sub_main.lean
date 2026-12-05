import Definitions.Def_Foundations_SigncryptionCCARawGame

open Foundations Foundations.SigncryptionCCARawGame SigabaNeo Foundations.SigncryptionCCAIdentityDriver

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (sid : W) (bit : Bool) (A : Machine 2)
    (ok : PKE.Correct p I) :
    let L:=PKE.cost I+1
    PKE.ccaExp p I false bit (machine sid A L) =
      (PKE.keyGen p I).bind fun keys => A.runWith
        (fun q => SigncryptionCCAIdentity.bySender p I sid bit keys.1 keys.2 (typed A.time L sid q))
        (PKE.view p keys.1) [] := by
  exact Foundations.SigncryptionCCARawGame.experiment p I sid bit A ok
