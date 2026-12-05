import Definitions.Def_Foundations_ThresholdSpanMatrixPass

open Foundations Foundations.ThresholdSpanMatrixPass
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField RSAHashWires RSAHashStages ShamirRoot
open ThresholdSpanPivotTape (arg cell)
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]

/-- One polynomial in the field bit width, row count and column count bounds the complete packed reduction pass, including every operand route and field operation. -/
theorem Foundations.ThresholdSpanMatrixPass.packed_matrix_cost : ∃ K e : ℕ,∀ s : Params,(machine s.q s.m s.j).cost≤K*(size s+1)^e := by
  sorry
