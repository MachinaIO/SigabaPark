import Definitions.Def_Foundations_OkamotoCollisionCost

open SigabaNeo Cslib Turing MultiTapeMachine Foundations
open Foundations.LogFieldShift Foundations.OkamotoCollisionTape

/-- Okamoto collision postprocessing has uniform polynomial cost in the binary public parameter width. -/
theorem Foundations.OkamotoCollisionCost.collision_uniform : ∃ K d : ℕ, ∀ (P : ZP) (v : P.Valid), (solve P v).M.cost ≤ K*(P.width+1)^d := by
  sorry
