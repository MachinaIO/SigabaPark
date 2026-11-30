import Definitions.Def_Foundations_SaltCollisionCost

open Foundations Foundations.SaltCollisionCost SigabaNeo SaltCollisionDriver
open Foundations.SaltedTargetRelay (W)

theorem Foundations.SaltCollisionCost.whole_machine_uniform : ∃ c e : ℕ, ∀ (g : Setup) (A : Machine 1) (j : ℕ) (x : W) (F : Machine),
    (terminal g A j x F).cost≤c*(size ⟨g,A,j,x,F⟩+1)^e := by
  sorry
