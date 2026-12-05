import Definitions.Def_Foundations_ThresholdBLSScheduledReply

namespace Foundations.ThresholdBLSScheduledReply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSLinear
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSRowTape
open GlueP Cascade.PacketRoute Yao.PrepWriter
open MerkleBounds ThresholdBLSBudgetRules

theorem _root_.solution {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (b : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hr : Poly z (fun i => (p i).rows)) (hb : Poly z b) :
    Poly z (fun i => (machine (p i) (b i)).bound) := by
  apply Foundations.ThresholdBLSScheduledReply.budget <;> assumption
end Foundations.ThresholdBLSScheduledReply
