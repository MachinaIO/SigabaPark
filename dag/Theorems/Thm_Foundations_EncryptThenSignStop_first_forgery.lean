import Definitions.Def_Foundations_EncryptThenSignStop

open Foundations Foundations.EncryptThenSignStop Cslib EncryptThenSignIntegrity

theorem Foundations.EncryptThenSignStop.first_forgery (K : Keys) (b : Bool) (A : ProbOracleComp Answer Bool) (s : List Signed) :
    (ProbOracleComp.runWith (signing K) (attack K b A (recipientLog K s)) s).map
      (fun z => sigWins K z.2 z.1) = outcome K b A (recipientLog K s) false := by
  sorry
