import Definitions.Def_WE_SumcheckFold

open AdvancedEncryption.WE.CircuitSAT AdvancedEncryption.WE.SumcheckFold

theorem AdvancedEncryption.WE.SumcheckFold.public_fold_pseudo_witness
    {F : Type*} [Field F] {n s : ℕ} (hs : 2 ≤ s) (r : F) :
    ∃ w : Fin (n + 1 + s) → F,
      foldedEval (modConstraints (allNand00 n s) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs) F w) r = 0 ∧
      ∃ k : Fin (1 + n + s + 1),
        modConstraints (allNand00 n s) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs) F w k ≠ 0 := by
  sorry
