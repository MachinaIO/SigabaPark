import Definitions.Def_Foundations_ThresholdBLSPackedKernel

open Foundations Foundations.ThresholdBLSPackedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes ThresholdBLSGroupedKernel
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d)

/-- The preparation machine cost is polynomial in width, dimension, owner count and total row count. -/
theorem Foundations.ThresholdBLSPackedKernel.packed_matrix_cost (w : ℕ) :
    let R := (List.ofFn counts).sum
    (machine counts M w).cost ≤ 500000*(1000000000000000000*(n+(2*R+8*n)+12)^3)*
        (1000000000000000000*(R+R*(w*d+w+(w*d+w)+8)+12)^3) := by
  sorry
