import Definitions.Def_Foundations_GQCheckedFork

open SigabaNeo Foundations Cslib SigabaNeo.Lattices.Algo
open Foundations.GQCheckedFork

/-- Compiled extraction from two arbitrary packets accepted by the checked GQ machine with shared key and commitment and distinct challenges. -/
theorem Foundations.GQCheckedFork.packet_extractor_uniform : ∃ K d : ℕ, ∀ W n e, (recover W n e).M.cost ≤ K*(W+e.size+1)^d := by
  sorry
