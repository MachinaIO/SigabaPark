import Definitions.Def_Foundations_ThresholdBLSPackedKernel

open Foundations Foundations.ThresholdBLSPackedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes ThresholdBLSGroupedKernel
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d)

/-- The public-size preparation machine replaces unselected equations with zero rows and emits the full rectangular matrix. -/
theorem Foundations.ThresholdBLSPackedKernel.runtime_matrix (w : ℕ) (J : Finset (Fin n)) :
    (machine counts M w).run (List.ofFn fun i => decide (i∈J)) =
      PMF.pure (((rows counts M J).map (word w)).flatten) := by
  sorry
