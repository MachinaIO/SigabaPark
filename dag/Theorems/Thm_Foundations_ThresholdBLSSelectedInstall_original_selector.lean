import Definitions.Def_Foundations_ThresholdBLSSelectedInstall

namespace Foundations.ThresholdBLSSelectedInstall
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Cascade.PacketChain

theorem original_selector (i : Inputs) (A : Adversary) (x : W) (t : ℕ) (a : F i.P) :
    (machine i A x t).run (i.P.val.g2 a.val)=(A.select.run x).bind fun raw =>
      (selected i t (selector i A x).bound).M.run (encodeTuple [raw,i.P.val.g2 a.val]) := by
  sorry
end Foundations.ThresholdBLSSelectedInstall
