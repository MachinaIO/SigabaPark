import Definitions.Def_Foundations_EncryptThenSignFair

open Foundations Foundations.EncryptThenSignFair Cslib EncryptThenSignIntegrity EncryptThenSignStop EncryptThenSignDifference

theorem solution (K : Keys) (b strong : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) :
    (ProbOracleComp.runWith (step K b strong) (monitor K A l) l).map Prod.fst =
      centered K b A l false := by
  exact Foundations.EncryptThenSignFair.simulation K b strong A l
