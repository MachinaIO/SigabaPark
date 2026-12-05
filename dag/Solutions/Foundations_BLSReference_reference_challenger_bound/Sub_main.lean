import Definitions.Def_Foundations_BLSReferenceBound

open SigabaNeo Foundations Foundations.ROM

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (P : Pairing.Certified.Params) (code : I ↪ Word) (Q : ℕ) (A : Machine 2) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1) * ((BLSReference.challengerSuccess P code Q A) true).toReal := by
  exact BLSReference.challenger_bound P code Q A
