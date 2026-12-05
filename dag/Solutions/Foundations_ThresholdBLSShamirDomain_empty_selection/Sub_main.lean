import Definitions.Def_Foundations_ThresholdBLSShamirDomain

open Foundations Foundations.ThresholdBLSShamirDomain
open Pairing ThresholdBLSLinear ThresholdBLSSource
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params)

theorem solution (cap : Limits) (state : List Bool) :
    parse cap (Choice.mk 0 0 [] state).word=some (Choice.mk 0 0 [] state) ∧
    ¬ ∃ p : Shamir.Params (F P) (Fin 0),p.threshold=0 := by
  apply Foundations.ThresholdBLSShamirDomain.empty_source
