import Definitions.Def_Foundations_ThresholdFormulaPath

open Foundations Foundations.ThresholdFormulaPath ThresholdFormulaSharing ThresholdFormulaMatrix
open scoped ENNReal

theorem Foundations.ThresholdFormulaPath.address_evaluation {I : Type} {q : ℕ} [Fact q.Prime] : {d : ℕ} → (f : Formula I d) → ∀ (j : Leaf f) (z : Col f),
    read (column f z).2 (leaf f j) (column f z).1=(entry f j z : ZMod q) := by
  sorry
