import Definitions.Def_Foundations_ThresholdSpanCompleteSolver

open Foundations Foundations.ThresholdSpanCompleteSolver
open SigabaNeo Cslib CurveField ShamirRoot ThresholdSpanPackedRows ThresholdSpanSolverStep ThresholdSpanEliminate
variable {q m n : ℕ} [Fact q.Prime]

/-- The tape reads an arbitrary packed augmented matrix over a prime field and returns the solution selected by pivot elimination and back substitution, or the inconsistent status. -/
theorem Foundations.ThresholdSpanCompleteSolver.complete_matrix_solver (rs : Fin m → Row (ZMod q) n) :
    ((machine q n m).M.run (encodeTuple [data rs])).map (decode q n)=PMF.pure (solve (List.ofFn rs)) := by
  sorry
