import Definitions.Def_Foundations_ThresholdBLSAccountSource

open Foundations
open Foundations.ThresholdBLSAccountSource
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSFraming ThresholdBLSSource
open SigabaNeo.Lattices.Algo Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

theorem solution (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    experiment P code A cap input Q=(start A cap input).bind fun
    | none => PMF.pure false
    | some c => match victim c with
      | none => PMF.pure false
      | some v => (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
        (uniformOfFintype (Fin c.n → F P)).bind fun a =>
          ThresholdBLSIndependent.frame P code v c.d Q (client P code A c) a (ThresholdBLSSecurity.field P ∘ H) := by
  apply Foundations.ThresholdBLSAccountSource.agreement <;> assumption
