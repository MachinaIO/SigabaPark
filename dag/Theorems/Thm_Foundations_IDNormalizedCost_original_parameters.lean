import Definitions.Def_Foundations_IDNormalizedCost

open SigabaNeo Foundations Foundations.IDNormalizedCost

/-- The bound charges the public parameter encoding, both verification algorithms, the original machine, the supplied transcript capacity and the slot count. -/
theorem Foundations.IDNormalizedCost.original_parameters : ∃ K d : ℕ,∀ i : Job,(IDNormalizedWrapper.machine i.k i.A i.vk i.ts).cost≤K*(size i+1)^d := by
  sorry
