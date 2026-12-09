import Definitions.Def_Foundations_ThresholdBLSShamirDirection

open Foundations
open Foundations.ThresholdBLSShamirDirection
open SigabaNeo Pairing ThresholdBLSLinear ThresholdBLSEmbedding
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
variable (J : Finset (Fin N))

theorem solution (h : ¬Shamir.authorized p J) (j : J) :
    slope P (ThresholdBLSShamir.matrix P p) (direction P p J h) j=0 := by
  apply Foundations.ThresholdBLSShamirDirection.hidden <;> assumption
