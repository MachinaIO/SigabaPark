import Mathlib
import Definitions.Def_WE_HGSW_LOHE

open AdvancedEncryption.WE.HGSWLOHE

theorem solution
    (q m L : ℕ)
    (A : Matrix (Fin L) (Fin m) (ZMod q))
    (s : Fin m → ZMod q)
    (e ezt : Fin L → ℤ)
    (x : ZMod q)
    (U : Fin L → ZMod q)
    (hU : ∀ k : Fin L, U k = (A.mulVec s) k + (ezt k : ZMod q)) :
    ∀ k : Fin L,
      hgswEnc A s e x k - U k =
        x * gadgetVec q L k + ((e k - ezt k : ℤ) : ZMod q) := by
  intro k
  unfold hgswEnc
  rw [hU k, Int.cast_sub]
  ring
