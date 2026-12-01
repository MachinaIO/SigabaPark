import Definitions.Def_Foundations_ThresholdBLSPackedRows

open Foundations Foundations.ThresholdBLSPackedRows
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ThresholdSpanEliminate ThresholdSpanTape ThresholdBLSShapePacket ThresholdBLSRectangularKernel
open ThresholdBLSKernelLayout ThresholdBLSGroupedKernel ThresholdBLSSelection PrimeShamirTapeSchemes
variable {q n d D R : ℕ} [Fact q.Prime]
variable (counts : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (counts n d) → Linear q d)

theorem solution (w : ℕ) (hw : 2*q≤2^w) (hd : d≤D) (a : ZMod q) (x : Fin D → ZMod q) :
    (ThresholdBLSRuntimeMatrix.machine q w R (D+1)).run (encodeTuple [
      dense w (matrix counts M n d D R), pack w x ++ toBits w (-a).val]) =
      PMF.pure (pack w (values (R:=R) (n:=n) counts M hd a x)) := by
  exact Foundations.ThresholdBLSPackedRows.evaluate counts M w hw hd a x
