import Definitions.Def_Foundations_ThresholdBLSRoster

open Foundations
open Foundations.ThresholdBLSRoster
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSIndependent
open Probability.PMF
variable (P : Certified.Params) {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
variable (code : M ↪ W)

theorem solution (v : I) (t Q : ℕ) (A : ThresholdBLSIndependent.Client I M P) :
    prob ((Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
      (uniformOfFintype (I → F P)).bind (fun a => frame P code v t Q A a (field P ∘ H)))) (·=true) ≤
    prob (ThresholdBLSSecurity.ordinary P code Q (adversary P code v A)) success := by
  apply Foundations.ThresholdBLSRoster.averaged <;> assumption
