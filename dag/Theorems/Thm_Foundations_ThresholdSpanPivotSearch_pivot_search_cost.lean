import Definitions.Def_Foundations_ThresholdSpanPivotSearch

open Foundations Foundations.ThresholdSpanPivotSearch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GlueP
open Yao.PrepWriter Cascade.PacketRoute ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
variable {n q : ℕ} [Fact q.Prime]

/-- The field-bit scan selecting a pivot has a concrete polynomial machine cost in row width and column count. -/
theorem Foundations.ThresholdSpanPivotSearch.pivot_search_cost (n w : ℕ) : (machine n w).M.cost≤
    GGMHM.KM*((2*(w*n)+1)+1*(8*((2*(w*n)+1)+1)+2)+2*(1+n*w*(n*w+n+7))+2)^2 := by
  sorry
