import Definitions.Def_Foundations_EncryptThenSignDifference

open Foundations Foundations.EncryptThenSignDifference Cslib
open Foundations.EncryptThenSignIntegrity (Keys)
open Foundations.EncryptThenSignCCA (host handler)

theorem solution (K : Keys) (b : Bool) (A : ProbOracleComp Reply Bool) :
    |(((ProbOracleComp.runWith (step K b false) A []).map Prod.fst) true).toReal -
     (((ProbOracleComp.runWith (host K b) (ProbOracleComp.simulate (handler K) A) []).map Prod.fst) true).toReal|
      ≤ bad K b A := by
  exact Foundations.EncryptThenSignDifference.difference K b A
