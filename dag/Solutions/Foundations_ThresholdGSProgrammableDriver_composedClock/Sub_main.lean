import Definitions.Def_Foundations_ThresholdGSProgrammableDriver

open Foundations Foundations.ThresholdGSProgrammableDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMStatefulDriver
variable {e : ℕ}

theorem solution (A : Machine 3) (N L : ℕ) (query : Plan 3 e) (view init : Machine) :
    let F := operations query view init
    let D := client A N (limit view init query)
    (reducer A N L query view init).cost ≤
      (InlineFwd.fwdFactor0 (ports F D.time L []) (clock F D.time L []) (width F D.time L []) 0 *
       InlineFwd.wsFactor 0) * D.cost := by
  exact Foundations.ThresholdGSProgrammableDriver.totalCost A N L query view init
