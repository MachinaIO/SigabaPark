import Definitions.Def_Foundations_SealedTagCPA

open Foundations
open Cslib SigabaNeo SealedTagHybrid
open Foundations.SealedTagCPA

theorem Foundations.SealedTagCPA.cpa_simulator (p e : Cipher.Params) (m : MAC.Params) (M : Impl MAC.sig) (km : W) (t : ℕ) (fits : Fits p e m M km t)
    (enc : W → PMF W) (b : Bool) (A : Machine 1) :
    (reduced p m M km A).IsQueryBounded A.time ∧
      ProbOracleComp.runWith (CPACipher.cpaOracle e enc b) (reduced p m M km A) () =
        A.runWith (CPACipher.cpaOracle p (encryptTagged m M km enc) b) (Cipher.paramsWord p) () := by
  sorry
