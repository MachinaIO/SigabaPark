import Definitions.Def_Foundations_ThresholdDKGSealedExecution

open Foundations
open Foundations.ThresholdDKGSealedExecution
variable {N : ℕ} {A : Type}
open Foundations.ThresholdDKGSealedExecution

theorem Foundations.ThresholdDKGSealedExecution.sealed_selection_integrity (t : ℕ) (verify : Fin N → A → Bool) (xs : List (Fin N × A)) (s : Board N A)
    (published : publicView t (xs.foldl (deliver t verify) empty)=some s)
    (L : Finset (Fin N)) (corrupt : L.card<t) :
    (ids s).card=t ∧ (∀ i a,s i=some a → (i,a)∈xs ∧ verify i a=true) ∧
    ∃ i∈ids s,i∉L := by
  sorry
