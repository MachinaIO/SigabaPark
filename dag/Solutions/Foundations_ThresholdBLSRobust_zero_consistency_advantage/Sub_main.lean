import Definitions.Def_Foundations_ThresholdBLSRobust

open Foundations
open Foundations.ThresholdBLSRobust
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSpan
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {I S R : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
variable [AddCommGroup R] [Module (F P) R] [Fintype R]

theorem solution {N : ℕ} (p : Shamir.Params (F P) (Fin N)) (x : F P) (r : Fin p.threshold → F P)
    (A : PMF (F P × Finset (Fin N) × (Fin N → W))) :
    A.map (challenge P p x r)=PMF.pure false := by
  apply Foundations.ThresholdBLSRobust.zero <;> assumption
