import Definitions.Def_Foundations_ThresholdSpanMatrixPass

open Foundations Foundations.ThresholdSpanMatrixPass
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField RSAHashWires RSAHashStages ShamirRoot
open ThresholdSpanPivotTape (arg cell)
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]

theorem solution : ∃ K e : ℕ,∀ s : Params,(machine s.q s.m s.j).cost≤K*(size s+1)^e :=
  Foundations.ThresholdSpanMatrixPass.uniform 
