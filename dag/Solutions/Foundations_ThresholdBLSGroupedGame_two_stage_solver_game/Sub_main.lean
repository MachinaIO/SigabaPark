import Definitions.Def_Foundations_ThresholdBLSGroupedGame

open Foundations Foundations.ThresholdBLSGroupedGame
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSelection ThresholdBLSSource
open ThresholdBLSOracle ThresholdBLSSecurity
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (counts : (n d : ℕ) → Fin n → ℕ)
variable (mat : (n d : ℕ) → Row (counts n d) → ThresholdSpanSharing.Form (F P) (Fin d → F P))
open Classical in

theorem solution (A : Adversary) (cap : Limits) (R : ℕ) (x : W) (Q : ℕ) :
    ordinary P code Q (simulator P counts mat A cap R x)=ThresholdBLSGroupedSource.experiment P code counts mat A cap R x Q := by
  exact Foundations.ThresholdBLSGroupedGame.law P code counts mat A cap R x Q
