import Definitions.Def_Foundations_ThresholdBLSPrefix

open Foundations
open Foundations.ThresholdBLSPrefix
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSOracle
open Probability.PMF
variable (P : Certified.Params) {M C : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem solution (first : ProbComp C) (N : C → ℕ)
    (p : ∀ c,Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin (N c)))
    (sets : ∀ c,Finset (Fin (N c))) (denied : ∀ c,¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized (p c) (sets c))
    (A : ∀ c,Client P (sets c)) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=(ProbComp.eval first).bind
      (fun c => game P code (ThresholdBLSShamir.matrix P (p c)) (fun ss => encodeTuple (List.ofFn ss)) (sets c) (A c) Q) := by
  apply Foundations.ThresholdBLSPrefix.threshold <;> assumption
