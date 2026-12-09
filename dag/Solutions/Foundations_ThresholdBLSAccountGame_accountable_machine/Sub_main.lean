import Definitions.Def_Foundations_ThresholdBLSAccountGame

open Foundations
open Foundations.ThresholdBLSAccountGame
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSAccountWin
open ThresholdBLSAccountPorts (limit terminal inputCap)
open Probability.PMF ThresholdBLSEvent
variable (P : Certified.Params) {N : ℕ} {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

open Classical

theorem solution {X : Type} (I : Machine) (A : Machine 2) (μ : PMF X) (v : X → Fin N) (t : X → ℕ)
    (a : X → Fin N → F P) (view : X → W) (k : F P) (H : M → F P) (Q : ℕ)
    (key : ∀ x,a x (v x)=k)
    (setup : I.run (P.val.g2 k.val)=μ.map (fun x => record P (a x) (v x) (view x))) :
    let O := BLSForgery.handler P code Q (scalar P k) (scalar P ∘ H)
    let src := μ.bind fun x => (A.runWith O (view x) []).map (fun z => decide
      (ThresholdBLSFraming.won P (v x) (t x) (a x) H (ThresholdBLSAccountSource.output code N z.1,z.2)))
    let dst := ((machine P I A N).runWith O (P.val.g2 k.val) []).map
      (fun z => BLSForgery.finish P code (scalar P k) (scalar P ∘ H) z.1 z.2)
    prob src (·=true) ≤ prob dst (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSAccountGame.bound <;> assumption
