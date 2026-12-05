import Definitions.Def_Foundations_ThresholdVESSNormalize

open Foundations
open Foundations.ThresholdVESSNormalize
open SigabaNeo Cslib ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSBoardTape (Job)
variable {q P N d k : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
open Foundations.ThresholdVESSNormalize

theorem solution (x : Fin N → ZMod q) (v : Source N k d → Additive H) (i : Fin (count (Target N d))) :
    ThresholdVESSLinearTape.evaluate (form (k:=k) x i) (fun j => (v ((idx _).symm j)).toMul.val)=
      (normalized x v ((idx _).symm i)).toMul.val := by
  apply Foundations.ThresholdVESSNormalize.modular (x:=x) (v:=v) (i:=i) <;> assumption
