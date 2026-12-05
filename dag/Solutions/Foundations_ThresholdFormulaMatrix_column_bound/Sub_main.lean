import Definitions.Def_Foundations_ThresholdFormulaMatrix

open Foundations Foundations.ThresholdFormulaMatrix ThresholdFormulaSharing
open scoped ENNReal

theorem solution {I : Type} : {d : ℕ} → (f : Formula I d) → Fintype.card (Col f)+1 ≤ Fintype.card (Leaf f) := by
  exact @Foundations.ThresholdFormulaMatrix.dim I
