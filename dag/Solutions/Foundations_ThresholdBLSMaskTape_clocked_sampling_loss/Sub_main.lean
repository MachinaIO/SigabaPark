import Definitions.Def_Foundations_ThresholdBLSMaskTape

open Foundations
open Foundations.ThresholdBLSMaskTape
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSCoins GenericThresholdSig.KeyLoop
open Probability.PMF
variable (P : Certified.Params)

theorem solution (t d : ℕ) (post : Machine) (input : W) (event : W → Prop) :
    survival t ^ d * prob ((uniformOfFintype (Fin d → F P)).bind
      (fun v => post.run (packet P v))) event ≤ prob ((machine P t d post).run input) event := by
  apply Foundations.ThresholdBLSMaskTape.bound <;> assumption
