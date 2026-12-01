import Definitions.Def_Foundations_SigncryptionCCAIdentityDriver

open Foundations Foundations.SigncryptionCCAIdentityDriver SigabaNeo
open Foundations.SigncryptionCCAIdentityWires (W)

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (s : W) (bit : Bool) (pk sk x : W)
    (A : Machine 2) (L : ℕ) (ok : PKE.Correct p I) (hk : (pk,sk)∈(PKE.keyGen p I).support)
    (bound : ∀ q st,∀ z∈(PKE.ccaOracle p I false bit pk sk q st).support,z.1.length≤L) :
    (machine s A L).runWith (PKE.ccaOracle p I false bit pk sk) x []=
      A.runWith (fun q => SigncryptionCCAIdentity.bySender p I s bit pk sk (typed A.time L s q)) x [] := by
  exact Foundations.SigncryptionCCAIdentityDriver.adaptive p I s bit pk sk x A L ok hk bound
