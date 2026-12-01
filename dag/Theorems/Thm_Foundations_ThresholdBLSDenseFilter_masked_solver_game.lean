import Definitions.Def_Foundations_ThresholdBLSDenseFilter

open Foundations Foundations.ThresholdBLSDenseFilter
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ShamirRoot RSAHashWires RSAHashStages PrimeShamirTapeSchemes
open ThresholdBLSGroupedKernel ThresholdBLSShapePacket ThresholdBLSRectangularKernel
open ThresholdBLSSelection ThresholdSpanTape
variable {q D R d n : ℕ} [Fact q.Prime]

theorem Foundations.ThresholdBLSDenseFilter.masked_solver_game (a : Fin R → Equation q D) (b : Fin R → Bool) : ((ThresholdBLSDenseFilter.machine q D R).run
    (encodeTuple [List.ofFn b,ThresholdBLSKernelLayout.dense (CurveField.W q) a])).map (ThresholdSpanCompleteSolver.decode q D)=
    PMF.pure (ThresholdSpanEliminate.solve (List.ofFn fun i => if b i then zeroRow else a i)) := by
  sorry
