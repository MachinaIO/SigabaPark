import Definitions.Def_Foundations_ThresholdFormulaDealer

open Foundations Foundations.ThresholdFormulaDealer ThresholdFormulaSharing ThresholdFormulaMatrix PrimeShamirWords PrimeShamirTapeSchemes Cslib SigabaNeo.Lattices.Algo
open scoped ENNReal

theorem solution {I : Type} {q d m k : ℕ} [Fact q.Prime] {f : Formula I d} {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (hf : fits q f)
    (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (J : Set I) (hj : ¬accepts J f) (a z : ZMod q) :
    SigmaProtocol.StatClose (PrimeShamirTapePrivacy.view w b (coeff rows cols) (visible rows J) a)
      (PrimeShamirTapePrivacy.view w b (coeff rows cols) (visible rows J) z) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  exact ThresholdFormulaDealer.privacy hw b hf rows cols J hj a z
