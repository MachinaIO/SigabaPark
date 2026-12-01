import Definitions.Def_Foundations_OPRFOneMoreNativePorts

open Foundations Foundations.OPRFOneMoreNativePorts
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape RejectionForward ThresholdAdaptiveForward
variable {G Y : Type}

theorem solution (C : Codec G Y) (U : PMF G) (power : G → G) (Q L B : ℕ)
    (req log : ROM.Word) (hq : req.length≤Q) (hs : log.length≤B) (len : ∀ g,(C.group g).length≤L) :
    Relay.FwdRuns (oracle C U power) (routine (0 : Fin 2) Q L B) (Inline.layout (m:=39) req [] log)
      (fun s => U.map fun v => (Inline.layout req (C.group v) log,{s with challenges:=s.challenges++[v]})) := by
  exact Foundations.OPRFOneMoreNativePorts.challenge C U power Q L B req log hq hs len
