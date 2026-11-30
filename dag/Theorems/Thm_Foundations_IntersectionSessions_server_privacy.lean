import Definitions.Def_Foundations_IntersectionSessions

open SigabaNeo Foundations Foundations.IntersectionSessions Cslib Cslib.Probability
open scoped ENNReal

theorem Foundations.IntersectionSessions.server_privacy {n : ℕ} (alice : List (BitString n)) (k : Word)
    (session : Word → BitString n → Trace → PMF Trace) (sim : Word → Trace → PMF Trace)
    (ε : ℝ≥0∞) (hs : ∀ x t, CloseTo (session k x t) (sim k t) ε) :
    CloseTo (fold (session k) alice []) (fold (fun _ : Unit => sim k) (List.replicate alice.length ()) [])
      (alice.length*ε) := by
  sorry
