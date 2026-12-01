import Definitions.Def_Foundations_ThresholdBLSGroupedKernel

open Foundations Foundations.ThresholdBLSGroupedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d) (J : Finset (Fin n))

theorem solution (w : ℕ) :
    let R := (List.ofFn counts).sum
    (ThresholdBLSGroupedRows.machine counts (fun i => word w (equation (M i)))).cost ≤
      500000*(1000000000000000000*(n+(2*R+8*n)+12)^3)*
        (1000000000000000000*(R+R*(2*(w*d+w)+1+8)+12)^3) := by
  apply Foundations.ThresholdBLSGroupedKernel.prepare_cost <;> assumption
