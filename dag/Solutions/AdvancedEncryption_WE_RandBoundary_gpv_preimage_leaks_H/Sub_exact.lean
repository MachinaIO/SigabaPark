import Definitions.Def_WE_RandBoundary

open AdvancedEncryption.WE.RandBoundary

theorem solution
    {q k N m n : ℕ}
    (R : Matrix (Fin k) (Fin N) (ZMod q))
    (A : Matrix (Fin k) (Fin m) (ZMod q))
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin k) (Fin n) (ZMod q))
    (hR : isGPVPreimage R A H) :
    R.transpose * lweSample A Z E = lweSample H Z (R.transpose * E) := by
  unfold isGPVPreimage at hR
  unfold lweSample
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hR]
