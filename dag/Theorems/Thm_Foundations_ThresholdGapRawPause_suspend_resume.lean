import Definitions.Def_Foundations_ThresholdGapRawPause

open Foundations
open Foundations.ThresholdGapRawPause
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot
variable (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig)
open Foundations.ThresholdGapRawPause

theorem Foundations.ThresholdGapRawPause.suspend_resume {α : Type} (A : Run α) (j n : ℕ) (b : Bool) (s : State) :
    (ProbOracleComp.runWith (counted (fun _ d => d) p I (fun l => decide (l<n+j+b.toNat))) A (n,s)).map
      (fun z => (z.1,z.2.2))=splitRun p I b A j s := by
  sorry
