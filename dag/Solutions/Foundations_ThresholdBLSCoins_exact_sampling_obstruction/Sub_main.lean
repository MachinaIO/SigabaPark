import Definitions.Def_Foundations_ThresholdBLSCoins

open Foundations
open Foundations.ThresholdBLSCoins
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSRoster
open Probability.PMF
variable (P : Certified.Params) {J : Type} [Fintype J] [DecidableEq J]

theorem solution (bits : ℕ) (sample : Fin (2^bits) → Fin P.val.q) :
    (uniformOfFintype (Fin (2^bits))).map sample ≠ uniformOfFintype (Fin P.val.q) := by
  apply Foundations.ThresholdBLSCoins.exact_obstruction <;> assumption
