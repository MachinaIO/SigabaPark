import Definitions.Def_Foundations_ThresholdBLSShamirSource

open Foundations Foundations.ThresholdBLSShamirSource
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirDomain ThresholdBLSOracle Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)


theorem solution (A : Adversary) (c : Choice) (Q : ℕ) (bad : c.n≤c.d ∨ P.val.q≤c.n) :
    round P code A Q c=PMF.pure none := by
  apply Foundations.ThresholdBLSShamirSource.abort <;> assumption
