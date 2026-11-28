import Definitions.Def_WE_IsingCut

open AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.IsingCut

theorem AdvancedEncryption.WE.IsingCut.max_cut_iff_sat {n s : ℕ} (hs : 0 < s) (φ : Circuit n s) :
    (∀ σ, isingCut φ hs σ ≤ 6 * s + 2) ∧
    (∀ σ, isingCut φ hs (fun v => !σ v) = isingCut φ hs σ) ∧
    ((∃ σ, isingCut φ hs σ = 6 * s + 2) ↔ ∃ x : Fin n → Bool, Satisfies φ x) ∧
    Nonempty ({σ : Fin (n + 2 + s) → Bool // isingCut φ hs σ = 6 * s + 2} ≃
      Bool × {x : Fin n → Bool // Satisfies φ x}) := by sorry
