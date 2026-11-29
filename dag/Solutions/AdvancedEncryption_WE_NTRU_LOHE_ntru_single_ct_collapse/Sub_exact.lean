import Definitions.Def_WE_NTRU_LOHE

open AdvancedEncryption.WE.NTRULOHE

theorem solution
    (R : Type*) [CommRing R] (f fInv h z g x : R)
    (hf : f * fInv = 1) :
    ntruZeroTest (ntruZeroTestKey h f) (ntruEnc fInv z g x) =
    x * (h * z) + h * g := by
  simp only [ntruZeroTest, ntruZeroTestKey, ntruEnc]
  calc
    (h * f) * ((g + z * x) * fInv)
        = (x * (h * z) + h * g) * (f * fInv) := by ring
    _ = (x * (h * z) + h * g) * 1 := by rw [hf]
    _ = x * (h * z) + h * g := by ring
