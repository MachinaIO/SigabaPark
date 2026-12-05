import Definitions.Def_Foundations_ThresholdBLSShamirSource

open Foundations Foundations.ThresholdBLSShamirSource
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirDomain ThresholdBLSOracle Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)


theorem solution (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    ordinary P code Q (simulator P A cap input)=experiment P code A cap input Q := by
  apply Foundations.ThresholdBLSShamirSource.law <;> assumption
