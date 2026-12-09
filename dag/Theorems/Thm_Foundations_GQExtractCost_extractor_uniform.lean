import Definitions.Def_Foundations_GQExtractCost

open SigabaNeo Foundations SigabaNeo.Lattices.Algo Cslib
open Foundations.GQExtractCost

/-- Uniform polynomial cost of the compiled GQ root extractor. -/
theorem Foundations.GQExtractCost.extractor_uniform : ∃ K d : ℕ, ∀ w B e, (GQExtract.extractor w B e).M.cost ≤ K*(w+B+e.size+1)^d := by
  sorry
