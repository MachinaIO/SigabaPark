import Definitions.Def_Foundations_GQIDSecurityCost

open SigabaNeo Cslib Foundations
open Foundations.GQIDSecurityCost Foundations.GQIDPassive

/-- A single fixed polynomial bounds the entire RSA inverter compiled from an arbitrary four-channel attacker. -/
theorem Foundations.GQIDSecurityCost.four_channel_cost : ∃ K d : ℕ, ∀ i : Inputs,
    (GQDirectTape.inverter i.p (i.k+1) i.h i.n i.e (relay i.p i.k i.h i.n i.e i.s i.A)).cost≤
      K*(size i+1)^d := by
  sorry
