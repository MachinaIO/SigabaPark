import Definitions.Def_Foundations_ThresholdSpanDynamicPass

open Foundations Foundations.ThresholdSpanDynamicPass
open SigabaNeo Cslib CurveField ThresholdSpanEliminate ThresholdSpanMatrixPass ThresholdSpanPackedRows
variable {q m n : ℕ} [Fact q.Prime]

/-- A single physical batch updates all augmented entries under the first runtime pivot and copies the matrix when the pivot row has no nonzero coefficient. -/
theorem Foundations.ThresholdSpanDynamicPass.runtime_pivot_pass (r : Row (ZMod q) n) (rs : Fin m → Row (ZMod q) n) :
    (machine q m n).run (encodeTuple (input r rs))=PMF.pure (encodeTuple (List.ofFn fun z : Z m n =>
      word q (aug (ThresholdSpanPaddedRounds.eliminate r (rs (point z).1)) (point z).2).val)) := by
  sorry
