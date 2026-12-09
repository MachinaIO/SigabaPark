import Definitions.Def_Foundations_ThresholdBLSGroupedKernel

open Foundations Foundations.ThresholdBLSGroupedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d) (J : Finset (Fin n))

theorem solution (w : ℕ) :
    (ThresholdBLSGroupedRows.machine counts (fun i => word w (equation (M i)))).run
      (List.ofFn (fun i => decide (i ∈ J))) =
      PMF.pure (encodeTuple ((system counts M J).map (word w))) := by
  apply Foundations.ThresholdBLSGroupedKernel.prepare <;> assumption
