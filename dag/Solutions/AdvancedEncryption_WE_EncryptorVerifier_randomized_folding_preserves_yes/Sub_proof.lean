import Definitions.Def_WE_EncryptorVerifier

open AdvancedEncryption.WE.EncryptorVerifier

theorem solution
    {K : Type*} [CommSemiring K] {k m : ℕ}
    (R : Matrix (Fin k) (Fin m) K) (v : Fin m → K) (hv : v = 0) :
    foldedEval R v = 0 := by
  subst hv
  funext t
  simp [foldedEval, Matrix.mulVec, dotProduct]
