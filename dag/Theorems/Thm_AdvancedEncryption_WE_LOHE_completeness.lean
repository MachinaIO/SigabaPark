import Definitions.Def_WE_LOHE

open AdvancedEncryption.WE.LOHE

theorem AdvancedEncryption.WE.LOHE.completeness
    {q m N n tauY B_e : ℕ}
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) ℤ)
    (w : Fin N → ℤ)
    (hw_dual : InDualLattice H w)
    (hw_norm : l1Norm w ≤ tauY)
    (hE : ∀ (i : Fin N) (l : Fin n), (E i l).natAbs ≤ B_e) :
    ∀ l : Fin n,
      loheLinearEval w (loheEnc H Z E) l = ((∑ i : Fin N, w i * E i l : ℤ) : ZMod q) ∧
      (∑ i : Fin N, w i * E i l).natAbs ≤ tauY * B_e := by sorry
