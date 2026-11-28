import Definitions.Def_WE_VandermondeDLWE_Audit

theorem AdvancedEncryption.WE.VandermondeDLWE.Audit.kernel_annihilates_signal
    (p : AdvancedEncryption.WE.Assumptions.DecomposedLWE.Params)
    (A : Matrix (Fin p.k) (Fin p.m) (ZMod p.q))
    (B : Fin p.t → Matrix (Fin p.m) (Fin p.n) ℤ)
    (s : Fin p.k → ZMod p.q)
    (e : Fin p.t → Fin p.n → ℤ)
    (v : Fin p.t → Fin p.n → ℤ)
    (hv : AdvancedEncryption.WE.VandermondeDLWE.Audit.IsRightKernel p B v) :
    AdvancedEncryption.WE.VandermondeDLWE.Audit.kernelLinearTest p
      (AdvancedEncryption.WE.VandermondeDLWE.Audit.offDiagSample p A B s e) v =
    (AdvancedEncryption.WE.VandermondeDLWE.Audit.kernelNoiseSum p e v : ZMod p.q) := by
  sorry
