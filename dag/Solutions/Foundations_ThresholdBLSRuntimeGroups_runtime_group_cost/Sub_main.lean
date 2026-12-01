import Definitions.Def_Foundations_ThresholdBLSRuntimeGroups

open Foundations Foundations.ThresholdBLSRuntimeGroups
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit GGMHM

theorem solution (w owners rows : ℕ) :
    (machine w owners rows).cost ≤ KM*(space w owners rows+2*(8*(space w owners rows+1)+2)+
      (1+(owners+rows)*(3*w+8))+2)^2 := by
  exact Foundations.ThresholdBLSRuntimeGroups.cost w owners rows
