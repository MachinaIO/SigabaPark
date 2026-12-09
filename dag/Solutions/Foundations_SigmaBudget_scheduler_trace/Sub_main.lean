import Definitions.Def_Foundations_SigmaBudget

open Foundations.SigmaBudget Foundations.SigmaMultiExtract
variable {C : Type} [Fintype C] [DecidableEq C] {B K : ℕ}

/-- Theorem 19.24. The scheduler that decrements the remaining global budget and branches on actual replay acceptance produces the trace used by the simultaneous extraction theorem. -/
theorem solution (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) :
    run success h v (List.finRange B) K=trace success h v := by
  exact scheduled success h v
