import Definitions.Def_Foundations_IDResumeCircuit

open SigabaNeo Foundations Foundations.IDResumeCircuit
open Foundations.IDRequestRoute (Arg)

/-- The input contains the request, saved registers, the delivered challenge and the validated verdict bit. The output contains the answer and the complete register word to install before resuming the adversary. -/
theorem Foundations.IDResumeCircuit.post_cost : ∃ K d : ℕ,∀ (i : Arg) (ch : Fin 4),((post ch).gate i).M.cost≤K*(IDRequestRoute.size i+1)^d := by
  sorry
