import Definitions.Def_Foundations_ThresholdBLSShamirProduct

open Foundations
open Foundations.ThresholdBLSShamirProduct
open Pairing ThresholdBLSLinear ThresholdBLSEmbedding Polynomial
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
variable (J : Finset (Fin N))

theorem solution (h : ¬Shamir.authorized p J) (i : Fin N) :
    slope P (ThresholdBLSShamir.matrix P p) (direction P p J h) i=∏ j∈J,factor P p i j := by
  apply Foundations.ThresholdBLSShamirProduct.slope_product <;> assumption
