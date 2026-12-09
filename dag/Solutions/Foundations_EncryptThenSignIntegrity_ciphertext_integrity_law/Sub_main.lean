import Definitions.Def_Foundations_EncryptThenSignIntegrity

open Foundations Foundations.EncryptThenSignIntegrity Cslib


theorem solution (K : Keys) (A : ProbOracleComp Reply CT) :
    (ProbOracleComp.runWith (signing K) ((candidate K) <$> (ProbOracleComp.simulate (wrapper K) A)) []).map
        (fun z => sigWins K z.2 z.1) =
      (ProbOracleComp.runWith (game K) A []).map
        (fun z => decide (z.1 ∉ z.2) && (openCT K true K.s K.pkS z.1).isSome) := by
  exact Foundations.EncryptThenSignIntegrity.integrity_law K A
