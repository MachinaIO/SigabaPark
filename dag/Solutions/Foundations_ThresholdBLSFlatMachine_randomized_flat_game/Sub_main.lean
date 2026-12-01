import Definitions.Def_Foundations_ThresholdBLSFlatMachine

open Foundations
open Foundations.ThresholdBLSFlatMachine
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSLocal
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSOracle (real)
open PrimeShamirTapeSchemes (pack)
variable {N : ℕ} (P : Certified.Params) {d : ℕ}
open ThresholdBLSInstalled (bound machine)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))

theorem solution {X : Type} (I : Machine) (A : Machine 2) (u r : X → Fin d → F P) (a : F P) (H : M → F P) (Q : ℕ)
    (μ : PMF X) (v : X → W)
    (setup : I.run (P.val.g2 a.val)=μ.map (fun x => privateRecord P mat (u x) (r x) (v x))) :
    (machine P N I A).runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (P.val.g2 a.val) []=
      μ.bind fun x => A.runWith (real P code (fun ss => encodeTuple (List.ofFn ss)) (fun i => mat i (a,r x+a • u x)) H Q) (v x) [] := by
  apply Foundations.ThresholdBLSFlatMachine.run <;> assumption
