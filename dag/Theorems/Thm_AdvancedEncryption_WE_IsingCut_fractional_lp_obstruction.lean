import Definitions.Def_WE_IsingCut

open AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.IsingCut

theorem AdvancedEncryption.WE.IsingCut.fractional_lp_obstruction :
    ∃ (n s : ℕ) (hs : 0 < s) (φ : Circuit n s),
      (∀ x : Fin n → Bool, ¬ Satisfies φ x) ∧
      (∀ σ : Fin (n + 2 + s) → Bool, isingCut φ hs σ < 6 * s + 2) ∧
      (∃ y : Fin (n + 2 + s) → Fin (n + 2 + s) → ℚ,
        IsMetricCut y ∧ isingCutFrac φ hs y = (6 * s + 2 : ℚ)) := by sorry
