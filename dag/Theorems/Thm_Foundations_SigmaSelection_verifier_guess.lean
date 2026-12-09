import Definitions.Def_Foundations_SigmaSelection

open Cslib Foundations.SigmaSelection
open scoped ENNReal
variable {I O : Type} [Fintype I] [Nonempty I] [DecidableEq I]

/-- Lemma 19.6, probability step. Guessing a uniform verifier index independently divides the successful output probability by the number of verifiers. -/
theorem Foundations.SigmaSelection.verifier_guess (D : PMF O) (pick : O → Option I) (i₀ : I) :
    trial (fun _ => D) pick true true = (D.map (fun o => (pick o).isSome) true)/(Fintype.card I) := by
  sorry
