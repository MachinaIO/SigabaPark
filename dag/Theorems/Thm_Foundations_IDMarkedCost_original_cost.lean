import Definitions.Def_Foundations_IDMarkedCost

open SigabaNeo Foundations Foundations.IDMarkedCost

/-- The cost includes the selected slot's unary encoding, the private challenge generator, the reply capacity and the two native public verification machines. -/
theorem Foundations.IDMarkedCost.original_cost : ∃ K d : ℕ,∀ v : Job,(IDMarkedClient.machine v.i v.A v.vk).cost≤K*(size v+1)^d := by
  sorry
