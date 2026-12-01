import Definitions.Def_Foundations_ThresholdBLSShamirSource

open Foundations Foundations.ThresholdBLSShamirSource
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirDomain ThresholdBLSOracle Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)


/-- For every first-stage machine and signing quota, the ordinary oracle program reproduces the source game. The source aborts with a losing transcript if d ≥ n or n ≥ q. The book’s Shamir parameters always satisfy d < n < q. -/
theorem Foundations.ThresholdBLSShamirSource.two_stage_program (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    ordinary P code Q (simulator P A cap input)=experiment P code A cap input Q := by
  sorry
