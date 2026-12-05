import Definitions.Def_Foundations_SigmaVariableCost

open SigabaNeo Cslib Foundations Foundations.SigmaVariableCost Foundations.SigmaShares

/-- Uniform time and description bound of the variable-width passive relay. -/
theorem Foundations.SigmaVariableCost.variable_uniform : ∃ C d : ℕ,∀ i : Args,
    (IDRelayTape.wrapper (sampler i) (limbs2 i.P i.Y) (IDRelayGame.replyLimit i.I (sampler i)) i.A).cost≤C*(size i+1)^d := by
  sorry
