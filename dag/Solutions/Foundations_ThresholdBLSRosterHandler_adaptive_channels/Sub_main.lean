import Definitions.Def_Foundations_ThresholdBLSRosterHandler

namespace Foundations.ThresholdBLSRosterHandler
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSOracle
open ThresholdBLSChoiceKernel (Inputs)
open ThresholdBLSRowTape ThresholdBLSSelection
open PrimeShamirTapeSchemes (pack)
open ThresholdBLSGroupReply (order row)
open ThresholdBLSLocal (cap hash_run)
open ThresholdBLSEmbedding (slope offset)
variable (i : Inputs) {n : ℕ} (counts : Fin n → ℕ)
variable {V : Type} [AddCommGroup V] [Module (F i.P) V] [Fintype V]
variable (mat : ThresholdBLSSelection.Row counts → ThresholdSpanSharing.Form (F i.P) V)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem _root_.solution (u r : V) (a : F i.P) (H : M → F i.P) (hn : n ≤ i.owners) (rows : (order counts).length ≤ i.rows) (Q B : ℕ) (v : W)
    (hb : cap i.P≤B) (hp : (privateRecord i counts mat u r v).length≤B) (z : Fin 2 × W) (log : List M) :
    ThresholdGSPrivatePorts.respond (procs i B) (cap i.P)
      (ThresholdBLSPairedHost.host (BLSForgery.handler i.P code Q (scalar i.P a) (scalar i.P ∘ H)) (g1Width i.P))
      (privateRecord i counts mat u r v) z log=
    real i.P code (ThresholdBLSSelection.grouped counts) (fun j => mat j (a,r+a • u)) H Q z log := by
  apply Foundations.ThresholdBLSRosterHandler.handler <;> assumption
end Foundations.ThresholdBLSRosterHandler
