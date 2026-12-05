import Definitions.Def_Foundations_EncryptThenSignTapeAttack

open Foundations Foundations.EncryptThenSignTapeAttack SigabaNeo Cslib EncryptThenSignIntegrity
open Foundations.EncryptThenSignStop (Answer)
open Foundations.EncryptThenSignPublicStop (outcome)

theorem solution (g : Setup) (h : Correct g) (A : ProbOracleComp Answer Bool) (fit : ∀ b,capacity g b A [] []) :
    |EncryptThenSignStop.realOne g.K false A - EncryptThenSignStop.realOne g.K true A| ≤
      |EncryptThenSignStop.ccaOne g.K false (EncryptThenSignFair.monitor g.K A []) -
        EncryptThenSignStop.ccaOne g.K true (EncryptThenSignFair.monitor g.K A [])| +
      (((ProbOracleComp.runWith (signing g.K) (forger g A) []).map fun z => sigWins g.K z.2 z.1) true).toReal := by
  exact Foundations.EncryptThenSignTapeAttack.tight g h A fit
