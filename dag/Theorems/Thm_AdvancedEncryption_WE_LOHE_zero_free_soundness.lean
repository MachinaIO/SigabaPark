import Definitions.Def_WE_LOHE

open AdvancedEncryption.WE.LOHE

theorem AdvancedEncryption.WE.LOHE.zero_free_soundness
    {q m N tauN : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (hNo : IsGapSVPNo H tauN)
    (w : Fin N → ℤ)
    (hw : w ≠ 0) :
    tauN < l1Norm w ∨ ∃ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * H i j ≠ 0 := by sorry
