import Definitions.Def_Foundations_ThresholdBLSSelection

open Foundations
open Foundations.ThresholdBLSSelection
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity ThresholdBLSEmbedding
variable (P : Certified.Params) {R I M C : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem solution {N : ℕ} (p : Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin N))
    (first : ProbComp C) (sets : C → Finset (Fin N))
    (denied : ∀ c,¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized p (sets c))
    (A : ∀ c,Client P (sets c)) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=(ProbComp.eval first).bind
      (fun c => game P code (ThresholdBLSShamir.matrix P p) (fun ss => encodeTuple (List.ofFn ss)) (sets c) (A c) Q) := by
  apply Foundations.ThresholdBLSSelection.shamir <;> assumption
