import Definitions.Def_Foundations_BonehBoyenNativeIBEHybrid

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.NativeIBEHybrid
open SigabaNeo Cslib CipherHybrid

theorem solution (p : IBE.Params) (I : Impl IBE.sig) (c : Cipher.Params) (E : Impl Cipher.sig)
    (domain : ∀ m, IBE.IsMsg p m → Cipher.IsMsg c m) (h : Word → Word → Word → Word)
    (b : Bool) (k : Word) (A : Machine 3) :
    (ProbOracleComp.runWith (Cipher.ssOracle c E b k)
      (client c (bbPlan p (setup p I) (extract p I) h)
        (A.machine.runOracle A.time (IBE.paramsWord p)) {}) false).map (fun r => (r.1.1,r.1.2.1)) =
      A.runWith (native p I c E h b k) (IBE.paramsWord p) {} := by
  apply Foundations.BonehBoyen.NativeIBEHybrid.adaptive <;> assumption
