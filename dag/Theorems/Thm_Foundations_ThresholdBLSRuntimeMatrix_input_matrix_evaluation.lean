import Definitions.Def_Foundations_ThresholdBLSRuntimeMatrix

open Foundations Foundations.ThresholdBLSRuntimeMatrix
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PrimeShamirTapeSchemes
open ThresholdSpanEliminate (dot)
variable {q R D : ℕ} [Fact q.Prime]

theorem Foundations.ThresholdBLSRuntimeMatrix.input_matrix_evaluation (w : ℕ) (hw : 2*q≤2^w) (a : Fin R → Fin D → ZMod q) (x : Fin D → ZMod q) :
    (ThresholdBLSRuntimeMatrix.machine q w R D).run (encodeTuple [raw w a,pack w x])=PMF.pure (pack w (fun i => dot (a i) x)) := by
  sorry
