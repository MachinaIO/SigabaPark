import Definitions.Def_Foundations_PKEHeaderRelay

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderRelay Foundations.PKE.AuthenticatedHeader
open scoped ENNReal

theorem solution (p src : PKE.Params) (I : Impl PKE.sig) (D : ℕ) (h : Domain p src D) (hc : Correct src I) {pk sk : W}
    (hk : (pk,sk)∈(keyGen src I).support) (single bit : Bool) (A : Machine 2) (x : W) :
    A.runWith (handler p D (ccaOracle src I single bit pk sk) single) x (merge []) =
      (A.runWith (oracle p src I D pk sk single bit) x []).map fun r => (r.1,merge r.2) := by
  exact Foundations.PKE.HeaderRelay.adaptive p src I D h hc hk single bit A x
