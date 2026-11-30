import Definitions.Def_Foundations_SignThenEncryptDummy

open Foundations Foundations.SignThenEncryptDummy Cslib SignThenEncryptCCA

theorem solution (K : Keys) (dummy : W → W) (hw : Width K dummy) (A : ProbOracleComp CIReply W) (b : Bool) :
    (ProbOracleComp.runWith (checkedHost K b) (distinguish K dummy A) []).map Prod.fst =
    (ProbOracleComp.runWith (game K dummy b) A []).map (fun z => win K z.1 z.2) := by
  exact Foundations.SignThenEncryptDummy.law K dummy hw A b
