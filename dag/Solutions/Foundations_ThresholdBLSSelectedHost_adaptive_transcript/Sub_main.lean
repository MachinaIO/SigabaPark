import Definitions.Def_Foundations_ThresholdBLSSelectedHost

namespace Foundations.ThresholdBLSSelectedHost
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSOracle
open ThresholdBLSChoiceKernel (Inputs)
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSRosterHandler (procs privateRecord)
open ThresholdBLSInstalled (bound)
variable (i : Inputs)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem _root_.solution {n : ℕ} (counts : Fin n → ℕ) {V : Type} [AddCommGroup V] [Module (F i.P) V] [Fintype V]
    (mat : ThresholdBLSSelection.Row counts → ThresholdSpanSharing.Form (F i.P) V) (I : Machine) (A : Machine 2)
    (a : F i.P) (H : M → F i.P) (Q : ℕ) (u r : V) (v : W) (hn : n ≤ i.owners)
    (hr : (ThresholdBLSGroupReply.order counts).length ≤ i.rows) (fit : (privateRecord i counts mat u r v).length ≤ I.time) :
    process i code I A a H Q (privateRecord i counts mat u r v)=
      A.runWith (real i.P code (ThresholdBLSSelection.grouped counts) (fun j => mat j (a,r+a • u)) H Q) v [] := by
  apply Foundations.ThresholdBLSSelectedHost.transcript <;> assumption
end Foundations.ThresholdBLSSelectedHost
