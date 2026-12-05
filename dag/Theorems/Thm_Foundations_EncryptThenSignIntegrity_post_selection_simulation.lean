import Definitions.Def_Foundations_EncryptThenSignIntegrity

open Foundations Foundations.EncryptThenSignIntegrity Cslib


theorem Foundations.EncryptThenSignIntegrity.post_selection_simulation (K : Keys) {α : Type} (A : ProbOracleComp Reply α) :
    (ProbOracleComp.runWith (signing K) (ProbOracleComp.simulate (wrapper K) A) []).map
      (fun z => (z.1,recipientLog K z.2)) = ProbOracleComp.runWith (game K) A [] := by
  sorry
