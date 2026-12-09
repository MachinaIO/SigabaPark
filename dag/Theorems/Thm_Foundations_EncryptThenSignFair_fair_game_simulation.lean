import Definitions.Def_Foundations_EncryptThenSignFair

open Foundations Foundations.EncryptThenSignFair Cslib EncryptThenSignIntegrity EncryptThenSignStop EncryptThenSignDifference

theorem Foundations.EncryptThenSignFair.fair_game_simulation (K : Keys) (b strong : Bool) (A : ProbOracleComp Answer Bool) (l : List CT) :
    (ProbOracleComp.runWith (step K b strong) (monitor K A l) l).map Prod.fst =
      centered K b A l false := by
  sorry
