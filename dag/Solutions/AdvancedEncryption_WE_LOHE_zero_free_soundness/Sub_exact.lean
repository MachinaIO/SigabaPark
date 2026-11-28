import Definitions.Def_WE_LOHE

open AdvancedEncryption.WE.LOHE

theorem solution
    {q m N tauN : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (hNo : IsGapSVPNo H tauN)
    (w : Fin N → ℤ)
    (hw : w ≠ 0) :
    tauN < l1Norm w ∨ ∃ j : Fin m, ∑ i : Fin N, (w i : ZMod q) * H i j ≠ 0 := by
  by_cases hdual : InDualLattice H w
  · exact Or.inl (hNo w hw hdual)
  · exact Or.inr (Classical.not_forall.mp hdual)
