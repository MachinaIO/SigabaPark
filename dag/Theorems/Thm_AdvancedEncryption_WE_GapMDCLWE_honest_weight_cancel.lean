import Mathlib
import Definitions.Def_WE_GapMDCLWE

open AdvancedEncryption.WE.GapMDCLWE

theorem AdvancedEncryption.WE.GapMDCLWE.honest_weight_cancel
    {q m N n : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) ℤ)
    (w : Fin N → ℤ)
    (hw_dual : IsDualCodeword H w)
    (l : Fin n) :
    dualTest w (codeEncY H Z E) l = ((∑ i : Fin N, w i * E i l : ℤ) : ZMod q) ∧
      ∀ (B_w B_e : ℤ), (∀ i : Fin N, |w i| ≤ B_w) → (∀ i : Fin N, |E i l| ≤ B_e) →
        |∑ i : Fin N, w i * E i l| ≤ (hammingWt w : ℤ) * B_w * B_e := by sorry
