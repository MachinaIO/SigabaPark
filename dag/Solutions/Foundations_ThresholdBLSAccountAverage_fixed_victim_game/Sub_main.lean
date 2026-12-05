import Definitions.Def_Foundations_ThresholdBLSAccountAverage

open Foundations
open Foundations.ThresholdBLSAccountAverage
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSAccountInstalled
open Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
variable {n : ℕ} (v : Fin (n+1))

theorem solution (state : W) (A : Machine 2) (threshold Q t : ℕ) :
    ThresholdBLSCoins.survival t ^ n *
      prob ((pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
        (uniformOfFintype (Fin (n+1) → F P)).bind fun a => play P code v state A threshold Q a (field P ∘ H)) (·=true) ≤
    prob (BLSForgery.experiment P code Q (machine P v state A t)) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSAccountAverage.bound <;> assumption
