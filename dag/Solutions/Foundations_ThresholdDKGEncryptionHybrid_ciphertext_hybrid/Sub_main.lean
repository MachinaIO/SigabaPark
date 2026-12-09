import Definitions.Def_Foundations_ThresholdDKGEncryptionHybrid

open Foundations
open Foundations.ThresholdDKGEncryptionHybrid
open Cslib.Probability.PMF
variable {N : ℕ} {S Msg Ct : Type} [Fintype Ct]
variable (setup : PMF S) (enc : S → Fin N → Msg → PMF Ct) (honest : Fin N → Bool)
variable (plain : S → Fin N → Msg) (zero : Msg) (test : S → (Fin N → Ct) → PMF Bool)
open Foundations.ThresholdDKGEncryptionHybrid

theorem solution (ε : ℝ) (h : ∀ i : Fin N,
    |((embed setup enc honest plain zero test i false) true).toReal -
      ((embed setup enc honest plain zero test i true) true).toReal| ≤ ε) :
    |((game setup enc honest plain zero test 0) true).toReal -
      ((game setup enc honest plain zero test N) true).toReal| ≤ N*ε := by
  apply Foundations.ThresholdDKGEncryptionHybrid.loss (ε:=ε) (h:=h) <;> assumption
