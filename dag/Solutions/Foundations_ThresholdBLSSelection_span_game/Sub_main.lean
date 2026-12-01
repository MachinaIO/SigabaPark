import Definitions.Def_Foundations_ThresholdBLSSelection

open Foundations
open Foundations.ThresholdBLSSelection
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity ThresholdBLSEmbedding
variable (P : Certified.Params) {R I M C : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem solution {N : ℕ} (d : Fin N → ℕ) (mat : Row d → ThresholdSpanSharing.Form (F P) R)
    (first : ProbComp C) (sets : C → Finset (Fin N))
    (denied : ∀ c,¬ThresholdSpanSharing.accepts mat (ThresholdBLSSpan.rows Sigma.fst (sets c)))
    (A : ∀ c, Client P (ThresholdBLSSpan.rows (I:=Row d) Sigma.fst (sets c))) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=(ProbComp.eval first).bind
      (fun c => game P code mat (grouped d) (ThresholdBLSSpan.rows Sigma.fst (sets c)) (A c) Q) := by
  apply Foundations.ThresholdBLSSelection.access <;> assumption
