import Definitions.Def_Foundations_ThresholdBLSInstalled

open Foundations
open Foundations.ThresholdBLSInstalled
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSLocal
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSOracle (real)
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N d : ℕ}
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))

theorem solution (I : Machine) (A : Machine 2) (u : Fin d → F P) (a : F P) (H : M → F P) (Q : ℕ)
    (μ : PMF (Fin d → F P)) (v : (Fin d → F P) → W)
    (setup : I.run (P.val.g2 a.val)=μ.map (fun r => privateRecord P mat u r (v r))) :
    (machine P N I A).runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (P.val.g2 a.val) []=
      μ.bind fun r => A.runWith (real P code (fun ss => encodeTuple (List.ofFn ss)) (fun i => mat i (a,r+a • u)) H Q) (v r) [] := by
  apply Foundations.ThresholdBLSInstalled.run <;> assumption
