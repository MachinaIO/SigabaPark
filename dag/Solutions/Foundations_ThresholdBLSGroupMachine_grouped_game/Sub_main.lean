import Definitions.Def_Foundations_ThresholdBLSGroupMachine

open Foundations
open Foundations.ThresholdBLSGroupMachine
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSLocal
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSOracle (real)
open PrimeShamirTapeSchemes (pack)
open ThresholdBLSGroupReply (row)
variable {N : ℕ} (counts : Fin N → ℕ) (P : Certified.Params) {d : ℕ}
open ThresholdBLSInstalled (bound)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : ThresholdBLSSelection.Row counts → ThresholdSpanSharing.Form (F P) (Fin d → F P))

theorem solution {X : Type} (I : Machine) (A : Machine 2) (u r : X → Fin d → F P) (a : F P) (H : M → F P) (Q : ℕ)
    (μ : PMF X) (v : X → W)
    (setup : I.run (P.val.g2 a.val)=μ.map (fun x => privateRecord P (mat ∘ row counts) (u x) (r x) (v x))) :
    (machine counts P I A).runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (P.val.g2 a.val) []=
      μ.bind fun x => A.runWith (real P code (ThresholdBLSSelection.grouped counts) (fun i => mat i (a,r x+a • u x)) H Q) (v x) [] := by
  apply Foundations.ThresholdBLSGroupMachine.run <;> assumption
