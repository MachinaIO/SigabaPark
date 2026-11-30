import Definitions.Def_Foundations_SessionGuess

open Foundations SigabaNeo

theorem Foundations.SessionGuess.ideal_verification_bound (A : Machine 2) (pub : List Bool) (m n b : ℕ)
    (budget : SessionGuess.Budget (A.machine.runOracle A.time pub) b) :
    SessionGuess.wins A pub m n (uniformWord (n*m)) ≤ (b:ℝ)/2^m ∧
    SessionGuess.wins A pub m n (uniformWord (n*m)) ≤ (A.time:ℝ)/2^m := by
  sorry
