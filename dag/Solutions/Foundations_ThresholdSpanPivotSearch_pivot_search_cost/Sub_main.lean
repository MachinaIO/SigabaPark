import Definitions.Def_Foundations_ThresholdSpanPivotSearch

open Foundations Foundations.ThresholdSpanPivotSearch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GlueP
open Yao.PrepWriter Cascade.PacketRoute ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
variable {n q : ℕ} [Fact q.Prime]

theorem solution (n w : ℕ) : (machine n w).M.cost≤
    GGMHM.KM*((2*(w*n)+1)+1*(8*((2*(w*n)+1)+1)+2)+2*(1+n*w*(n*w+n+7))+2)^2 :=
  Foundations.ThresholdSpanPivotSearch.cost n w
