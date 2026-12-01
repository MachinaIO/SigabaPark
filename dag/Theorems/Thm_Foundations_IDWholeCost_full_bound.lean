import Definitions.Def_Foundations_IDWholeCost

open SigabaNeo Foundations Foundations.IDWholeCost Foundations.IDWholeRelay

/-- The polynomial charges the original adversary, all pre- and postprocessors, the carrier tape alphabet, the initial state and all reply and state bounds. -/
theorem Foundations.IDWholeCost.full_bound (n m : ℕ) : ∃ K d : ℕ,∀ i : Job n m,(wrapper i.p i.A i.ws i.L).cost ≤ K*(size i+1)^d := by
  sorry
