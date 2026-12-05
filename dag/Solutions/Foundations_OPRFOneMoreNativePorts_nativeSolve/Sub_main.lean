import Definitions.Def_Foundations_OPRFOneMoreNativePorts

open Foundations Foundations.OPRFOneMoreNativePorts
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape RejectionForward ThresholdAdaptiveForward
variable {G Y : Type}

theorem solution (C : Codec G Y) (U : PMF G) (power : G → G) (Q L B : ℕ)
    (v : G) (log : ROM.Word) (hq : (C.group v).length≤Q) (hs : log.length≤B)
    (len : (C.group (power v)).length≤L) :
    Relay.FwdRuns (oracle C U power) (routine (1 : Fin 2) Q L B) (Inline.layout (m:=39) (C.group v) [] log)
      (fun s => PMF.pure (Inline.layout (C.group v) (C.group (power v)) log,{s with solves:=s.solves+1})) := by
  exact Foundations.OPRFOneMoreNativePorts.solve C U power Q L B v log hq hs len
