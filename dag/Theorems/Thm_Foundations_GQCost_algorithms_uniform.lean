import Definitions.Def_Foundations_GQCost

open SigabaNeo Foundations SigabaNeo.Lattices.Algo Cslib
open Foundations.GQCost Foundations.GQTape

/-- Uniform polynomial cost of the GQ protocol algorithms in binary widths and sampling precision. -/
theorem Foundations.GQCost.algorithms_uniform : ∃ K d : ℕ, ∀ i : Args,
    (commit i.w i.e i.s).M.cost + (powStage (L i) i.b).M.cost + (verify (L i) i.e i.b).M.cost + (simulate i.w i.e i.b i.s).M.cost ≤ K*(size i+1)^d := by
  sorry
