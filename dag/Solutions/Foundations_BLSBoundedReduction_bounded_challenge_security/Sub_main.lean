import Definitions.Def_Foundations_BLSBoundedReduction

open SigabaNeo Foundations Foundations.ROM Foundations.BLSBoundedReduction

theorem solution {I : Type} [Fintype I] [DecidableEq I] (P : Pairing.Certified.Params) (code : I ↪ Word) (Q t : ℕ) (A : Machine 2) :
    ((keep t*keep t)^(A.time+1)).toReal * prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.72*((Q:ℝ)+1)*((success P code Q t A) true).toReal := by
  exact BLSBoundedReduction.bounded_challenger P code Q t A
