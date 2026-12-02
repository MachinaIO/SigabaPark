import Definitions.Def_WE_EncryptorVerifier

theorem AdvancedEncryption.WE.EncryptorVerifier.single_challenge_linear_cheating
    {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (r : Fin (n + 2) → K) :
    ∃ z : Fin (n + 2) → K, (∃ i, z i ≠ 0) ∧ ∑ i : Fin (n + 2), r i * z i = 0 := by
  sorry
