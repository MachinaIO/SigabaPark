import Mathlib
import Definitions.Def_WE_GapMDCLWE

open AdvancedEncryption.WE.GapMDCLWE

theorem AdvancedEncryption.WE.GapMDCLWE.minkowski_dual_bound
    {q m N : ℕ}
    (hq : 0 < q)
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (K : ℕ)
    (hcard : q ^ m < (K + 1) ^ N) :
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ (∀ i : Fin N, |w i| ≤ (K : ℤ)) ∧ IsDualCodeword H w := by sorry
