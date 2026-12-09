import Definitions.Def_Foundations_ThresholdSpanPivotTape

open Foundations Foundations.ThresholdSpanPivotTape
open SigabaNeo Cslib CurveField ShamirRoot RSAHashStages
variable {q : ℕ} [Fact q.Prime]

theorem solution {n : ℕ} (r s : ThresholdSpanEliminate.Row (ZMod q) n) (j l : Fin n) (hn : r.1 j≠0) :
    (cell q).M.run (arg (r.1 j) (s.1 j) (r.1 l) (s.1 l))=
      PMF.pure (word q ((ThresholdSpanEliminate.reduce r j s).1 l).val) :=
  Foundations.ThresholdSpanPivotTape.row r s j l hn
