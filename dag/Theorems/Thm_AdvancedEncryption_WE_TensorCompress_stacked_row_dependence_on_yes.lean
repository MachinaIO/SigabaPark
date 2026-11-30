import Definitions.Def_WE_TensorCompress

open AdvancedEncryption.WE.TensorCompress

theorem AdvancedEncryption.WE.TensorCompress.stacked_row_dependence_on_yes
    {K : Type*} [CommRing K] [IsDomain K] {d L : ℕ}
    (w : Fin L → K) (M : Fin L → Matrix (Fin d) (Fin d) K)
    (u v : Fin d → K)
    (hw : ∃ j₀ : Fin L, w j₀ ≠ 0)
    (h_yes : isRankOne u v (linComb w M))
    (A : Matrix (Fin 2) (Fin d) K) :
    ∃ c : Fin 2 × Fin L → K,
      (∃ p : Fin 2 × Fin L, c p ≠ 0) ∧
      (∀ col : Fin d, ∑ p : Fin 2 × Fin L, c p * stackedRow A M p col = 0) := by
  sorry
