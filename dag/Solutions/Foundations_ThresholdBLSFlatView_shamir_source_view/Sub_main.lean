import Definitions.Def_Foundations_ThresholdBLSFlatView

namespace Foundations.ThresholdBLSFlatView
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot GlueP Yao.PrepWriter Cascade.PacketRoute
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSLinear

theorem _root_.solution (B : ℕ) (a b st pk : W) (ps ss : List W) (h : (encodeTuple [a,b,
    encodeTuple [st,pk,encodeTuple (ps.map fun y => encodeTuple [y]),encodeTuple (ss.map fun y => encodeTuple [y])]]).length≤B) :
    (machine B).M.run (encodeTuple [a,b,encodeTuple [st,pk,encodeTuple (ps.map fun y => encodeTuple [y]),
      encodeTuple (ss.map fun y => encodeTuple [y])]])=PMF.pure (encodeTuple [a,b,encodeTuple [st,pk,encodeTuple ps,encodeTuple ss]]) := by
  apply Foundations.ThresholdBLSFlatView.run <;> assumption
end Foundations.ThresholdBLSFlatView
