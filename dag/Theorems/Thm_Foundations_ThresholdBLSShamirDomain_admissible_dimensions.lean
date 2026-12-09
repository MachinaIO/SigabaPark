import Definitions.Def_Foundations_ThresholdBLSShamirDomain

open Foundations Foundations.ThresholdBLSShamirDomain
open Pairing ThresholdBLSLinear ThresholdBLSSource
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params)

theorem Foundations.ThresholdBLSShamirDomain.admissible_dimensions (n d : ℕ) :
    (∃ p : Shamir.Params (F P) (Fin n),p.threshold=d) ↔ d<n ∧ n<P.val.q := by
  sorry
