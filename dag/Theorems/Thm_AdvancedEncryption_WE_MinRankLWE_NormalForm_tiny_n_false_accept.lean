import Definitions.Def_WE_MinRankLWE_NormalForm

open AdvancedEncryption.WE.MinRankLWE.NormalForm

theorem AdvancedEncryption.WE.MinRankLWE.NormalForm.tiny_n_false_accept :
    (∀ (q B n : ℕ) [NeZero q], 2 * B + 1 ≤ q →
      (Finset.univ.filter (fun y : Fin n → ZMod q => ∀ l, isSmallMod q B (y l))).card ≤
        smallBoxCard q B n) ∧
    smallBoxCard (2 ^ 60) (2 ^ 27 - 1) 4 * 2 ^ 128 ≤ (2 ^ 60) ^ 4 := by
  sorry
