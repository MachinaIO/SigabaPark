import Definitions.Def_Foundations_SessionGuess

open Foundations SigabaNeo

theorem solution (A : Machine 2) (pub : List Bool) (m n b : ℕ)
    (budget : SessionGuess.Budget (A.machine.runOracle A.time pub) b) :
    SessionGuess.wins A pub m n (uniformWord (n*m)) ≤ (b:ℝ)/2^m ∧
    SessionGuess.wins A pub m n (uniformWord (n*m)) ≤ (A.time:ℝ)/2^m := by
  exact ⟨SessionGuess.machine_ideal A pub m n b budget,
    SessionGuess.machine_ideal A pub m n A.time (SessionGuess.time_budget A pub)⟩
