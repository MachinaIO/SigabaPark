import Definitions.Def_Foundations_ThresholdSpanPivotSearch

open Foundations Foundations.ThresholdSpanPivotSearch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GlueP
open Yao.PrepWriter Cascade.PacketRoute ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
variable {n q : ℕ} [Fact q.Prime]

/-- The physical pivot search on a packed prime-field row returns its first nonzero coordinate or the empty word for the zero row. -/
theorem Foundations.ThresholdSpanPivotSearch.first_nonzero_pivot (w : ℕ) (hw : q≤2^w) (r : Row (ZMod q) n) :
    (machine n w).M.run (encodeTuple [pack w r.1])=PMF.pure (answer (pivot r)) := by
  sorry
