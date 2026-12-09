import Definitions.Def_Foundations_ThresholdBLSScheduledReply

namespace Foundations.ThresholdBLSScheduledReply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSLinear
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSRowTape
open GlueP Cascade.PacketRoute Yao.PrepWriter

theorem _root_.solution (i : Inputs) (B : ℕ) (sig hash slope offset schedule v flat out : W)
    (fit : (encodeTuple [encodeTuple [sig,hash],record slope offset schedule v]).length≤B)
    (compute : ∀ L,(encodeTuple [sig,hash]).length≤L → (encodeTuple [slope,offset,[]]).length≤L →
      (ThresholdBLSReply.machine i.P i.rows L).run (encodeTuple [encodeTuple [sig,hash],encodeTuple [slope,offset,[]]])=PMF.pure flat)
    (render : (ThresholdBLSRuntimeGroups.machine (2*g1Width i.P+1) i.owners i.rows).run
      (encodeTuple [if sig=[] then [] else schedule,flat])=PMF.pure out) :
    (machine i B).M.run (encodeTuple [encodeTuple [sig,hash],record slope offset schedule v])=PMF.pure out := by
  apply Foundations.ThresholdBLSScheduledReply.pipeline <;> assumption
end Foundations.ThresholdBLSScheduledReply
