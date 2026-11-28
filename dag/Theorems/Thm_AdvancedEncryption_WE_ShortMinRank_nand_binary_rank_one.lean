import Definitions.Def_WE_ShortMinRank

open AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.ShortMinRank

theorem AdvancedEncryption.WE.ShortMinRank.nand_binary_rank_one
    (n s : ℕ) (hs : 0 < s) (φ : Circuit n s) (x : Fin n → Bool) (hsat : Satisfies φ x) :
    ∃ w : Fin (n + 1 + s) → ℤ,
      (∀ i, w i = 0 ∨ w i = 1) ∧
      (∀ i j, outerProd w i j = 0 ∨ outerProd w i j = 1) ∧
      ValidNandMatrix φ hs (outerProd w) := by
  sorry
