import Definitions.Def_Foundations_FSOnlineExecution

open Foundations
open SigabaNeo Cslib ROM FiatShamirROMSound FSSavedRun FSHistorySound FSSoundDispatch
open Foundations.FSOnlineExecution

theorem solution (h : ROM.Params) (v : Word → PMF Word) {α : Type} (N j : ℕ) (P : Split.Prog Port Word α) {k : ℕ} (qb : P.IsQueryBounded k)
    (i : ℕ) (fit : i+k≤N) (r : Fin (j+2)) (s : St) (ok : FSLocalHash.Good h i s.1) (width : Width h v) :
    ProbOracleComp.runWith (FSOnlineExecution.native h v N j) P (r,s)=ProbOracleComp.runWith (FSOnlineSound.one h v j) P (r,s) := by
  apply FSOnlineExecution.run <;> assumption
