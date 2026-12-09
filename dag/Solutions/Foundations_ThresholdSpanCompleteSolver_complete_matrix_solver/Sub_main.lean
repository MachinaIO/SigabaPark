import Definitions.Def_Foundations_ThresholdSpanCompleteSolver

open Foundations Foundations.ThresholdSpanCompleteSolver
open SigabaNeo Cslib CurveField ShamirRoot ThresholdSpanPackedRows ThresholdSpanSolverStep ThresholdSpanEliminate
variable {q m n : ℕ} [Fact q.Prime]

theorem solution (rs : Fin m → Row (ZMod q) n) :
    ((machine q n m).M.run (encodeTuple [data rs])).map (decode q n)=PMF.pure (solve (List.ofFn rs)) :=
  Foundations.ThresholdSpanCompleteSolver.run rs
