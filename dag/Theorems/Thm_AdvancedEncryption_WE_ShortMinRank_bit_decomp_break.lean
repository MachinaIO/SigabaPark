import Definitions.Def_WE_ShortMinRank

open AdvancedEncryption.WE.ShortMinRank

theorem AdvancedEncryption.WE.ShortMinRank.bit_decomp_break
    (q d1 d2 m : ℕ)
    (M_r : Matrix (Fin d1) (Fin d2) (ZMod q))
    (Z : Matrix (Fin d2) (Fin m) (ZMod q))
    (E_0 E_1 : Matrix (Fin d1) (Fin m) (ZMod q)) :
    gadgetEncY 1 M_r Z E_1 - (2 : ZMod q) • gadgetEncY 0 M_r Z E_0 =
      E_1 - (2 : ZMod q) • E_0 := by
  sorry
