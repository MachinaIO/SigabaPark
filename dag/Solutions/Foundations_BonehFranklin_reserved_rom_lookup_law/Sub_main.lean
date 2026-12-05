import Definitions.Def_Foundations_BonehFranklinReservedIndex

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.ReservedIndex
open SigabaNeo Cslib ROM

theorem solution (P : CP) (idx : ℕ) {α : Type}
    (client : ProbOracleComp (fun _ : Word => S P) α) :
    (ProbOracleComp.runWith (plain P) client []).bind (fun r => (pack P idx r.2).map (r.1,·)) =
      (BLSGroupROM.uniformScalar P).bind fun β => ProbOracleComp.runWith (hidden P idx) client (β,[]) := by
  apply Foundations.BonehFranklin.ReservedIndex.adaptive <;> assumption
