import Definitions.Def_Foundations_FSReductionBudget

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution : ∃ K d : ℕ, ∀ a : FSReductionBudget.Args,
    FSReductionBudget.work a ≤ K*(FSReductionBudget.width a+1)^d := by
  exact FSReductionBudget.uniform
