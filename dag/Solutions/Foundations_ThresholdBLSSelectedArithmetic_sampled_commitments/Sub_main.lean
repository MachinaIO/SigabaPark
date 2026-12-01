import Definitions.Def_Foundations_ThresholdBLSSelectedArithmetic

namespace Foundations.ThresholdBLSSelectedArithmetic
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ShamirRoot
open ThresholdBLSLinear ThresholdBLSSource ThresholdBLSStackTape ThresholdBLSStackProgram
open ThresholdBLSChoiceKernel ThresholdBLSRowTape
open PrimeShamirTapeSchemes (pack)

theorem _root_.solution (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P) :
    Steps i after (push (pack (width i) r) (preState i c (i.P.val.g2 a.val) hd u)) (afterState i c hd u r a) := by
  apply Foundations.ThresholdBLSSelectedArithmetic.post <;> assumption
end Foundations.ThresholdBLSSelectedArithmetic
