import Definitions.Def_Foundations_FDHAdaptiveVerification

open Foundations FDHAdaptiveVerification
open Classical SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptiveGuessLoss

/-- The adaptive two-port FDH machine with its final ROM verifier loses at most its clock plus one under fresh-slot challenge programming. -/
theorem solution (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (A : Machine 2) (input : Word) :
    let C := FDHAdaptiveVerification.verified h allowed f A input
    ∃ j : Fin (A.time+1),prob (ProbOracleComp.runWith (simulated h allowed f) C empty)
      (fun r => ∃ m,accepted m r.1=true ∧ m∉r.2.schemeLog) ≤
      (A.time+1 : ℕ)*prob ((uniformWord h.outLen).bind fun x =>
        FDHAdaptiveGuess.atSlot h allowed f accepted (some (f x)) C j empty) (·=true) := by
  exact FDHAdaptiveVerification.loss h allowed f A input
