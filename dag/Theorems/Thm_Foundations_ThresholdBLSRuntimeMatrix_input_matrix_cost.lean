import Definitions.Def_Foundations_ThresholdBLSRuntimeMatrix

open Foundations Foundations.ThresholdBLSRuntimeMatrix
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PrimeShamirTapeSchemes
open ThresholdSpanEliminate (dot)
variable {q R D : ℕ} [Fact q.Prime]
open MerkleBounds GQCost ThresholdBLSBudgetRules

theorem Foundations.ThresholdBLSRuntimeMatrix.input_matrix_cost {ι : Type} {z : ι → ℕ} (q w r d : ι → ℕ) [∀ i,Fact (q i).Prime]
    (hw : Poly z w) (hr : Poly z r) (hd : Poly z d) : Poly z (fun i => (ThresholdBLSRuntimeMatrix.machine (q i) (w i) (r i) (d i)).cost) := by
  sorry
