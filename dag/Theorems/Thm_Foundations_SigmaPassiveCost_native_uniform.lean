import Definitions.Def_Foundations_SigmaPassiveCost

open Foundations Foundations.SigmaPassiveCost Foundations.SigmaShares

/-- A single polynomial bounds the complete simulated direct adversary, charging its subroutines and the ordinary attacker. -/
theorem Foundations.SigmaPassiveCost.native_uniform : ∃ C d : ℕ,∀ i : Args,
    (IDRelayTape.wrapper (sampler i) (limbs2 i.P i.Y) (IDRelayGame.replyLimit i.I (sampler i)) i.A).cost≤C*(size i+1)^d := by
  sorry
