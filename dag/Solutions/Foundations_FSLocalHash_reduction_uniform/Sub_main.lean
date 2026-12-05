import Definitions.Def_Foundations_FSLocalHash

open Foundations SigabaNeo Cslib
open Foundations.FSLocalHash Foundations.ROM Foundations.FSHistorySound Foundations.FiatShamirROMSound
open scoped ENNReal

theorem solution  {α} (h : ROM.Params) (N : ℕ) {P : Split.Prog Port Word α} {n : ℕ} (qb : P.IsQueryBounded n)
    (i : ℕ) (fit : i+n≤N) (s : ROM.State) (good : Good h i s) :
    ProbOracleComp.runWith (service h N) P s = ProbOracleComp.runWith (O h) P s := by
  exact FSLocalHash.run h N qb i fit s good
