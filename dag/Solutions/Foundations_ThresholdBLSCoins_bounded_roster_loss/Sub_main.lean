import Definitions.Def_Foundations_ThresholdBLSCoins

open Foundations
open Foundations.ThresholdBLSCoins
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSRoster
open Probability.PMF
variable (P : Certified.Params) {J : Type} [Fintype J] [DecidableEq J]

theorem solution {M I : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
    (code : M ↪ W) (v : I) (threshold Q t : ℕ) (A : ThresholdBLSIndependent.Client I M P) :
    survival t ^ Fintype.card {i : I // i≠v} *
      prob ((pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
        (uniformOfFintype (I → F P)).bind (fun a => ThresholdBLSIndependent.frame P code v threshold Q A a (field P ∘ H)))) (·=true) ≤
    prob ((vector P t).bind (fun r : ThresholdBLSIndependent.Rest P v =>
      ordinary P code Q (ThresholdBLSFraming.reduce P code v A (ThresholdBLSIndependent.split P v (0,r))))) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSCoins.accountable <;> assumption
