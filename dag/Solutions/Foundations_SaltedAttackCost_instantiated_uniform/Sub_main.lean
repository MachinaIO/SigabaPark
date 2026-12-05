import Definitions.Def_Foundations_SaltedAttackCost

open Foundations Foundations.SaltedAttackCost SigabaNeo

theorem solution : ∃ c e : ℕ, ∀ i : Input,(attack i).cost≤c*(size i+1)^e := by
  exact Foundations.SaltedAttackCost.uniform
