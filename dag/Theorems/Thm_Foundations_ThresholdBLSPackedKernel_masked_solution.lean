import Definitions.Def_Foundations_ThresholdBLSPackedKernel

open Foundations Foundations.ThresholdBLSPackedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes ThresholdBLSGroupedKernel
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d)

/-- Elimination on the padded matrix returns a masking direction that kills every selected owner row. -/
theorem Foundations.ThresholdBLSPackedKernel.masked_solution (J : Finset (Fin n))
    (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,ThresholdSpanEliminate.solve (rows counts M J)=some u ∧
      ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  sorry
