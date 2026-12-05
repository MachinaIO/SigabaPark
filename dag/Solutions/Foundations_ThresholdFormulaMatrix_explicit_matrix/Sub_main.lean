import Definitions.Def_Foundations_ThresholdFormulaMatrix

open Foundations Foundations.ThresholdFormulaMatrix ThresholdFormulaSharing
open scoped ENNReal

theorem solution {I : Type} {q : ℕ} [Fact q.Prime] : {d : ℕ} → (f : Formula I d) → ∀ (a : ZMod q) (w : Leaf f → ZMod q),
    (a,w) ∈ code f ↔ ∃ r : Col f → ZMod q, ∀ j, w j=eval f a r j := by
  exact @Foundations.ThresholdFormulaMatrix.represents I q _
