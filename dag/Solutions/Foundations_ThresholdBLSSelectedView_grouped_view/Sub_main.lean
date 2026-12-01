import Definitions.Def_Foundations_ThresholdBLSSelectedView

namespace Foundations.ThresholdBLSSelectedView
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot
open ThresholdBLSSource ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSStackTape ThresholdBLSStackProgram
open ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic ThresholdBLSGroupReply
open PrimeShamirTapeSchemes (pack)
variable (i : Inputs) (c : Choice) (hd : c.d ≤ i.cols) (u r : Fin i.cols → F i.P) (a : F i.P)

theorem _root_.solution (hn : c.n ≤ i.owners) (hr : (order (i.counts c.n c.d)).length ≤ i.rows) :
    ∃ s,Steps i commands (afterState i c hd u r a) s ∧ answer.value s=groupedRecord i c hd u r a := by
  apply Foundations.ThresholdBLSSelectedView.install <;> assumption
end Foundations.ThresholdBLSSelectedView
