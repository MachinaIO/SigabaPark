import Definitions.Def_Foundations_ThresholdBLSOwnerMask

open Foundations Foundations.ThresholdBLSOwnerMask
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM
open ThresholdBLSRuntimeGroups (Word schedule)

theorem solution (owners rows : ℕ) : (machine owners rows).cost ≤ GGMHM.KM*(cap owners rows+
    2*(8*(cap owners rows+1)+2)+(1+10*(owners+rows))+2)^2 := by
  exact Foundations.ThresholdBLSOwnerMask.cost owners rows
