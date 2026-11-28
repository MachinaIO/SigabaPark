import Definitions.Def_WE_SumcheckFold

open AdvancedEncryption.WE.SumcheckFold

theorem AdvancedEncryption.WE.SumcheckFold.univariate_fold_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {M : ℕ} (c : Fin M → F) (hc : ∃ k : Fin M, c k ≠ 0) :
    (Finset.univ.filter (fun r : F => foldedEval c r = 0)).card ≤ M - 1 := by
  sorry
