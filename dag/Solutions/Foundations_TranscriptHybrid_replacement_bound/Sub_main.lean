import Definitions.Def_Foundations_TranscriptHybrid

open Foundations.TranscriptHybrid
variable {K V : Type} (keys : PMF K) (real sim : K → PMF V) (finish : K → List V → PMF Bool)

/-- Section 20.4.2. Replacing Q conversations changes the final success probability by at most Q times the worst of the explicit one-transcript distinguishing advantages. -/
theorem solution (Q : ℕ) (δ : ℝ)
    (single : ∀ i<Q, advantage keys real sim finish i (Q-(i+1)) ≤ δ) :
    |(experiment keys real sim finish Q 0 true).toReal -
      (experiment keys real sim finish 0 Q true).toReal| ≤ Q*δ := by
  exact replacement keys real sim finish Q δ single
