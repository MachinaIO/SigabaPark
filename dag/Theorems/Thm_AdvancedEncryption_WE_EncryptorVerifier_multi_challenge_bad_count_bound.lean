import Definitions.Def_WE_EncryptorVerifier

open AdvancedEncryption.WE.EncryptorVerifier

theorem AdvancedEncryption.WE.EncryptorVerifier.multi_challenge_bad_count_bound
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k m : ℕ}
    (v : Fin (m + 1) → K) (hv : ∃ j0 : Fin (m + 1), v j0 ≠ 0) :
    Fintype.card { R : Matrix (Fin k) (Fin (m + 1)) K // foldedEval R v = 0 } =
      (Fintype.card K) ^ (k * m) := by
  sorry
