import Definitions.Def_WE_VandermondeDLWE

theorem solution
    (p : AdvancedEncryption.WE.Assumptions.DecomposedLWE.Params) :
    AdvancedEncryption.WE.Assumptions.VandermondeDLWE.realLawAt p 1 =
      AdvancedEncryption.WE.Assumptions.DecomposedLWE.realLaw p := by
  simp only [AdvancedEncryption.WE.Assumptions.VandermondeDLWE.realLawAt,
    AdvancedEncryption.WE.Assumptions.DecomposedLWE.realLaw, one_pow, one_mul]
