import Definitions.Def_Foundations_BonehBoyenCipherHybrid

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CipherHybrid
open SigabaNeo Cslib

theorem solution {S α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (bit : Bool)
    (k : Word) (plan : Plan S) (P : ProbOracleComp Reply α) (s : S) :
    (ProbOracleComp.runWith (Cipher.ssOracle p I bit k) (client p plan P s) false).map Prod.fst =
      ProbOracleComp.runWith (handler p I bit k plan) P (s,false) := by
  apply Foundations.BonehBoyen.CipherHybrid.adaptive <;> assumption
