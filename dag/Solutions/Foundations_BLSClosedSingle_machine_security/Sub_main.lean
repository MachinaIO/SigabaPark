import Definitions.Def_Foundations_BLSClosedSingle

open Foundations SigabaNeo ROM BLSClosedSingle

theorem solution {I : Type} [Fintype I] [DecidableEq I] (P : Pairing.Certified.Params)
    (code : I ↪ Word) (R : BLSRecognition.Message code) (Q L : ℕ) (A : Machine 2)
    (bound : ∀ i,(code i).length ≤ L) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code R Q (BLSBoundedReduction.precision A.time) L A) true).toReal := by
  exact BLSClosedSingle.closed_security P code R Q L A bound
