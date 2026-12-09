import Definitions.Def_Foundations_ThresholdGSReportCapacity

open Foundations Foundations.ThresholdGSReportCapacity
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSReportLoop ThresholdGSReportExecution

theorem solution (M : Machine) (w : ℕ) (b v s : Word) (rs : List Row)
    (good : ∀ r∈rs,r.1.length=w ∧ r.2.length=w) :
    let B := cap (scale M w b v s) rs.length
    (ThresholdGSReportLoop.loop (OPRFOneMorePairResult.machine M) w B rs.length).run (memory w s b rs [] v)=
      fold M b v rs s [] := by
  exact Foundations.ThresholdGSReportCapacity.physical M w b v s rs good
