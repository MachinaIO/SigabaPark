import Definitions.Def_Foundations_EncryptThenSignTapeAttack

open Foundations Foundations.EncryptThenSignTapeAttack SigabaNeo Cslib EncryptThenSignIntegrity
open Foundations.EncryptThenSignStop (Answer)
open Foundations.EncryptThenSignPublicStop (outcome)

theorem solution (g : Setup) (h : Correct g) (b : Bool) (A : ProbOracleComp Answer Bool)
    (s : List Signed) (fit : capacity g b A (recipientLog g.K s) s) :
    (ProbOracleComp.runWith (signing g.K) (attack g b A (recipientLog g.K s)) s).map
      (fun z => sigWins g.K z.2 z.1) = outcome g.K b A (recipientLog g.K s) false := by
  exact Foundations.EncryptThenSignTapeAttack.success g h b A s fit
