import Definitions.Def_WE_EncryptorVerifier

open AdvancedEncryption.WE.EncryptorVerifier

theorem AdvancedEncryption.WE.EncryptorVerifier.randomized_folding_preserves_yes
    {K : Type*} [CommSemiring K] {k m : ℕ}
    (R : Matrix (Fin k) (Fin m) K) (v : Fin m → K) (hv : v = 0) :
    foldedEval R v = 0 := by
  sorry
