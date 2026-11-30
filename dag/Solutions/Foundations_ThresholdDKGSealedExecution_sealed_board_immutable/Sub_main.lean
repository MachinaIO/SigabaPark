import Definitions.Def_Foundations_ThresholdDKGSealedExecution

open Foundations
open Foundations.ThresholdDKGSealedExecution
variable {N : ℕ} {A : Type}
open Foundations.ThresholdDKGSealedExecution

theorem solution (t : ℕ) (verify : Fin N → A → Bool) (s : Board N A) (ready : t≤(ids s).card)
    (xs : List (Fin N × A)) : xs.foldl (deliver t verify) s=s := by
  apply Foundations.ThresholdDKGSealedExecution.freeze (t:=t) (verify:=verify) (s:=s) (ready:=ready) (xs:=xs) <;> assumption
