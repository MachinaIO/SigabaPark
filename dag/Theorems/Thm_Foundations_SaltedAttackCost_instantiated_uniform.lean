import Definitions.Def_Foundations_SaltedAttackCost

open Foundations Foundations.SaltedAttackCost SigabaNeo

theorem Foundations.SaltedAttackCost.instantiated_uniform : ∃ c e : ℕ, ∀ i : Input,(attack i).cost≤c*(size i+1)^e := by
  sorry
