import Definitions.Def_Foundations_ThresholdBLSKernelBudget

open Foundations Foundations.ThresholdBLSKernelBudget
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape

theorem Foundations.ThresholdBLSKernelBudget.preparation_budget : ∃ C e : ℕ,∀ {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
    (M : Row counts → Linear q d) (w : ℕ),
    (ThresholdBLSKernelLayout.prepare counts M w).cost≤C*(n+(List.ofFn counts).sum+d+w+1)^e := by
  sorry
