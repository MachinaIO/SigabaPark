import Definitions.Def_WE_SumcheckFold

open AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.SumcheckFold

theorem AdvancedEncryption.WE.SumcheckFold.l2_energy_zero_iff_sat
    {n s : ℕ} (hs : 0 < s) (φ : Circuit n s) :
    ((∃ w : Fin (n + 1 + s) → ℤ, l2Energy φ hs w = 0) ↔ (∃ x : Fin n → Bool, Satisfies φ x)) ∧
      (∀ w : Fin (n + 1 + s) → ℤ, 0 ≤ l2Energy φ hs w) := by
  sorry
