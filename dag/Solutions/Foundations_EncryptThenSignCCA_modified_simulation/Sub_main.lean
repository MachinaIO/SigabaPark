import Definitions.Def_Foundations_EncryptThenSignCCA

open Foundations Foundations.EncryptThenSignCCA Cslib
open Foundations.EncryptThenSignIntegrity (Keys)


theorem solution (K : Keys) {α : Type} (A : ProbOracleComp Reply α) (b : Bool) :
    ProbOracleComp.runWith (host K b) (ProbOracleComp.simulate (handler K) A) [] =
    ProbOracleComp.runWith (modified K b) A [] := by
  exact Foundations.EncryptThenSignCCA.simulation K A b
