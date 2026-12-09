import Definitions.Def_Foundations_ThresholdBLSFlatRosterHost

namespace Foundations.ThresholdBLSFlatRosterHost
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSOracle
open ThresholdBLSChoiceKernel (Inputs)
open ThresholdBLSRowTape ThresholdBLSSource
open ThresholdBLSGroupReply (order)
open ThresholdBLSRosterHandler (privateRecord)
open ThresholdBLSLocal (cap hash_run)
open ThresholdBLSShamirShape (one)
variable (p : Inputs)
variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module (F p.P) V] [Fintype V]
variable (mat : ThresholdBLSSelection.Row (one n d) → ThresholdSpanSharing.Form (F p.P) V)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem _root_.solution (u r : V) (a : F p.P) (H : M → F p.P) (hn : n ≤ p.owners) (rows : (order (one n d)).length ≤ p.rows) (Q B : ℕ) (v : W)
    (hb : cap p.P≤B) (hp : (privateRecord p (one n d) mat u r v).length≤B) (z : Fin 2 × W) (log : List M) :
    ThresholdGSPrivatePorts.respond (procs p B) (cap p.P)
      (ThresholdBLSPairedHost.host (BLSForgery.handler p.P code Q (scalar p.P a) (scalar p.P ∘ H)) (g1Width p.P))
      (privateRecord p (one n d) mat u r v) z log=
    real p.P code (fun ss : Fin n → W => encodeTuple (List.ofFn ss)) (fun j => mat ⟨j,0⟩ (a,r+a • u)) H Q z log := by
  apply Foundations.ThresholdBLSFlatRosterHost.handler <;> assumption
end Foundations.ThresholdBLSFlatRosterHost
