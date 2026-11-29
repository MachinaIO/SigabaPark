import Mathlib
import Definitions.Def_WE_HGSW_LOHE

open AdvancedEncryption.WE.HGSWLOHE

/-- Linear zero-test collapse for HGSW ciphertexts. For any linear zero-test hint
`U : Fin L → ZMod q` satisfying `∀ k, U k = (A.mulVec s) k + (ezt k : ZMod q)`, subtracting `U`
from an individual HGSW ciphertext `hgswEnc A s e x` strips the uniform LWE mask `(A.mulVec s) k`
from every gadget coordinate `k`, leaving `x * gadgetVec q L k + ((e k - ezt k : ℤ) : ZMod q)`. -/
theorem AdvancedEncryption.WE.HGSW_LOHE.linear_zerotest_collapse
    (q m L : ℕ)
    (A : Matrix (Fin L) (Fin m) (ZMod q))
    (s : Fin m → ZMod q)
    (e ezt : Fin L → ℤ)
    (x : ZMod q)
    (U : Fin L → ZMod q)
    (hU : ∀ k : Fin L, U k = (A.mulVec s) k + (ezt k : ZMod q)) :
    ∀ k : Fin L,
      hgswEnc A s e x k - U k =
        x * gadgetVec q L k + ((e k - ezt k : ℤ) : ZMod q) := by sorry
