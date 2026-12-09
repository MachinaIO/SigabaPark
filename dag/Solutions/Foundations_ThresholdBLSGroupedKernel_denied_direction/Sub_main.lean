import Definitions.Def_Foundations_ThresholdBLSGroupedKernel

open Foundations Foundations.ThresholdBLSGroupedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d) (J : Finset (Fin n))

theorem solution (denied : ¬ ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,ThresholdSpanEliminate.solve (system counts M J)=some u ∧
      ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  apply Foundations.ThresholdBLSGroupedKernel.kernel <;> assumption
