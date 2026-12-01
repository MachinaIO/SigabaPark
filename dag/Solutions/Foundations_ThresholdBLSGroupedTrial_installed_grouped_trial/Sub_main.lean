import Definitions.Def_Foundations_ThresholdBLSGroupedTrial

namespace Foundations.ThresholdBLSGroupedTrial
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity ThresholdBLSOracle
open ThresholdBLSSelection ThresholdBLSChoiceKernel ThresholdBLSSelectedArithmetic
open Probability.PMF
variable (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (A : Adversary)

theorem _root_.solution (c : Choice) (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols) (hr : (ns i c).sum ≤ i.rows)
    (u r : Fin i.cols → F i.P) (k : BLSGroupROM.Scalar i.P) (H : M → BLSGroupROM.Scalar i.P) (Q : ℕ)
    (hidden : ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,localVector hd u)=0) (I : Machine)
    (fit : (ThresholdBLSSelectedView.groupedRecord i c hd u r (field i.P k)).length≤I.time) :
    process i code A I k H Q (ThresholdBLSSelectedView.groupedRecord i c hd u r (field i.P k))=
      play i code A c k H Q (localVector hd r+field i.P k • localVector hd u) := by
  apply Foundations.ThresholdBLSGroupedTrial.played <;> assumption
end Foundations.ThresholdBLSGroupedTrial
