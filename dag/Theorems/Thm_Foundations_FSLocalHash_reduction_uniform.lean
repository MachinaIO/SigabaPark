import Definitions.Def_Foundations_FSLocalHash

open Foundations SigabaNeo Cslib
open Foundations.FSLocalHash Foundations.ROM Foundations.FSHistorySound Foundations.FiatShamirROMSound
open scoped ENNReal

theorem Foundations.FSLocalHash.reduction_uniform  {α} (h : ROM.Params) (N : ℕ) {P : Split.Prog Port Word α} {n : ℕ} (qb : P.IsQueryBounded n)
    (i : ℕ) (fit : i+n≤N) (s : ROM.State) (good : Good h i s) :
    ProbOracleComp.runWith (service h N) P s = ProbOracleComp.runWith (O h) P s := by sorry
