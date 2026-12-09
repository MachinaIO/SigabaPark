import Definitions.Def_Foundations_IDRepeatedGuess

open SigabaNeo Foundations Foundations.IDRepeatedHost Cslib

/-- Uniform verifier guessing in the complete concurrent machine experiment. -/
theorem Foundations.IDRepeatedHost.native_guess {r : ℕ} [NeZero r] (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    ((real r p I A).map (fun a => (winner a.2.2).isSome) true)/r ≤
      ((Probability.PMF.uniformOfFintype (Fin r)).bind (fun j => external j p I A) true) := by
  sorry
