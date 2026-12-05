import Definitions.Def_Foundations_ThresholdSpanPivotBatch

open Foundations Foundations.ThresholdSpanPivotBatch
open SigabaNeo Cslib CurveField ShamirRoot ThresholdSpanEliminate
open ThresholdSpanPivotTape (arg cell)
variable {q n : ℕ} [Fact q.Prime]

theorem solution (r : Row (ZMod q) n) (j : Fin n) (hn : r.1 j≠0) (zs : List (Row (ZMod q) n × Col n))
    (L : ℕ) (fits : (encodeTuple (zs.map (item r j))).length≤L) :
    (batch q L zs.length).run (encodeTuple (zs.map (item r j)))=PMF.pure (encodeTuple (zs.map (result r j))) :=
  Foundations.ThresholdSpanPivotBatch.run r j hn zs L fits
