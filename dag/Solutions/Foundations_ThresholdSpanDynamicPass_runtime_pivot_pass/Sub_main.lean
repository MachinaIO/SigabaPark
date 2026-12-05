import Definitions.Def_Foundations_ThresholdSpanDynamicPass

open Foundations Foundations.ThresholdSpanDynamicPass
open SigabaNeo Cslib CurveField ThresholdSpanEliminate ThresholdSpanMatrixPass ThresholdSpanPackedRows
variable {q m n : ℕ} [Fact q.Prime]

theorem solution (r : Row (ZMod q) n) (rs : Fin m → Row (ZMod q) n) :
    (machine q m n).run (encodeTuple (input r rs))=PMF.pure (encodeTuple (List.ofFn fun z : Z m n =>
      word q (aug (ThresholdSpanPaddedRounds.eliminate r (rs (point z).1)) (point z).2).val)) :=
  Foundations.ThresholdSpanDynamicPass.run r rs
