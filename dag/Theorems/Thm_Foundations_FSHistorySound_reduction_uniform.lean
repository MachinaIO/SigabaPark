import Definitions.Def_Foundations_FSHistorySound

open Foundations SigabaNeo Cslib
open Foundations.FSHistorySound Foundations.ROM Foundations.FSSavedRun Foundations.FiatShamirROMSound
open scoped ENNReal

theorem Foundations.FSHistorySound.reduction_uniform  {α} (h : ROM.Params) (P : Split.Prog Port Word α) (s : ROM.State)
    (r : History Port ROM.State α) (hr : r ∈ (walk (O h) P s).support)
    (u c : Word) (mem : (u,c) ∈ r.1.2.table) :
    (u,c) ∈ s.table ∨ ∃ fr ∈ r.2, fr.1.1.2=u ∧ fr.2=c ∧ fresh h fr.1.1 fr.1.2.1=true := by sorry
