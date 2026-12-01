import Definitions.Def_Foundations_FSSoundDispatch

open Foundations
open Cslib SigabaNeo ROM FSHistorySound FSSavedRun FiatShamirROMSound
open scoped ENNReal
open Foundations.FSSoundDispatch

theorem solution  {α : Type} (h : ROM.Params) (j : ℕ) (P : Split.Prog Port Word α)
    (r : Fin (j+2)) (s : St) :
    (ProbOracleComp.runWith (FSPhaseDispatch.host j 0 (tagged h (fun _ => uniformWord h.outLen))) P (r,s)).map
      (fun v => (v.1,v.2.2)) =
    (walk (O h) P s.1).map (fun v => (v.1.1,v.1.2,if r.val=0 then s.2 else pick h v (r.val-1) s.2)) := by
  apply FSSoundDispatch.trace <;> assumption
