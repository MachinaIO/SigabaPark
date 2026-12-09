import Definitions.Def_Foundations_EncryptThenSignCCA

open Foundations Foundations.EncryptThenSignCCA Cslib
open Foundations.EncryptThenSignIntegrity (Keys)


theorem Foundations.EncryptThenSignCCA.modified_simulation (K : Keys) {α : Type} (A : ProbOracleComp Reply α) (b : Bool) :
    ProbOracleComp.runWith (host K b) (ProbOracleComp.simulate (handler K) A) [] =
    ProbOracleComp.runWith (modified K b) A [] := by
  sorry
