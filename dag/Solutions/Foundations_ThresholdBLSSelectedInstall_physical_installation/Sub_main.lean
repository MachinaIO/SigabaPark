import Definitions.Def_Foundations_ThresholdBLSSelectedInstall

namespace Foundations.ThresholdBLSSelectedInstall
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSStackTape ThresholdBLSStackProgram ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Cascade.PacketChain

theorem _root_.solution (i : Inputs) (c : Choice) (a : F i.P) (t B : ℕ)
    (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols) (hr : (ns i c).sum ≤ i.rows) (hb : c.bits.length=c.n)
    (fit : (encodeTuple [c.word,i.P.val.g2 a.val]).length≤B)
    (deny : ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition)) :
    ∃ u : Fin i.cols → F i.P,(selected i t B).M.run (encodeTuple [c.word,i.P.val.g2 a.val])=
      (ThresholdBLSCoins.vector i.P t).map (fun r => ThresholdBLSSelectedView.groupedRecord i c hd u r a) ∧
      ∀ j : ThresholdBLSSelection.Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0 := by
  apply Foundations.ThresholdBLSSelectedInstall.run <;> assumption
end Foundations.ThresholdBLSSelectedInstall
