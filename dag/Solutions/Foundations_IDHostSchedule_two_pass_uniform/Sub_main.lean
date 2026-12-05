import Definitions.Def_Foundations_IDHostSchedule

open SigabaNeo Foundations Foundations.IDCompiledCost Foundations.IDHostSchedule

/-- Two native invocations with shared private coins and data-dependent splicing of the second challenge bank. -/
theorem solution : ∃ K d : ℕ,∀ i : Arg,(scheduler.gate i).M.cost≤K*(size i+1)^d := by
  exact IDHostSchedule.uniform
