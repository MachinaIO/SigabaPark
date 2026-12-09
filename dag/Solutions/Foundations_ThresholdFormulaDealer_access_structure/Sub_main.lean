import Definitions.Def_Foundations_ThresholdFormulaDealer

open Foundations Foundations.ThresholdFormulaDealer ThresholdFormulaSharing ThresholdFormulaMatrix PrimeShamirWords PrimeShamirTapeSchemes Cslib SigabaNeo.Lattices.Algo
open scoped ENNReal

theorem solution {I : Type} {q d m k : ℕ} [Fact q.Prime] {f : Formula I d} (hf : fits q f) (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (J : Set I) :
    ThresholdSpanSharing.accepts (linear (q := q) rows cols) (visible rows J) ↔ accepts J f := by
  exact ThresholdFormulaDealer.recognizes hf rows cols J
