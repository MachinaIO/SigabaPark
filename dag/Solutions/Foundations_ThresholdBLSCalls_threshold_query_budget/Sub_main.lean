import Definitions.Def_Foundations_ThresholdBLSCalls

open Foundations
open Foundations.ThresholdBLSCalls
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity
variable (P : Certified.Params) {R I : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
variable {M C : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem solution (first : ProbComp C) (N : C → ℕ)
    (p : ∀ c,Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin (N c)))
    (sets : ∀ c,Finset (Fin (N c))) (denied : ∀ c,¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized (p c) (sets c))
    (A : ∀ c,Client P (sets c)) (n : ℕ) (bound : ∀ c pk pub sec,(A c pk pub sec).IsQueryBounded n) :
    ∃ B : W → ProbOracleComp Spec W,(∀ pk,(B pk).IsQueryBounded (n+n)) ∧ ∀ Q,
      ordinary P code Q B=(ProbComp.eval first).bind (fun c => game P code (ThresholdBLSShamir.matrix P (p c))
        (fun ss => encodeTuple (List.ofFn ss)) (sets c) (A c) Q) := by
  apply Foundations.ThresholdBLSCalls.threshold <;> assumption
