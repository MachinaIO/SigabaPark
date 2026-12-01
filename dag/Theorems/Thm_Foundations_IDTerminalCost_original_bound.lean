import Definitions.Def_Foundations_IDTerminalCost

open SigabaNeo Foundations Foundations.IDTerminalCost Foundations.IDNormalizedCost

/-- The larger internal query clock covers the synthetic terminal request. The output capacity uses the original session parameters, avoiding a circular bound. -/
theorem Foundations.IDTerminalCost.original_bound : ∃ K d : ℕ,∀ i : Job,(IDTerminalPorts.machine i.k i.A i.vk i.ts).cost≤K*(z i+1)^d := by
  sorry
