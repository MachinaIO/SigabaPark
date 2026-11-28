import Definitions.Def_WE_ShortMinRank

open AdvancedEncryption.WE.ShortMinRank

theorem AdvancedEncryption.WE.ShortMinRank.crt_slot_break
    (p1 Q d1 d2 m : ℕ)
    (M_r : Matrix (Fin d1) (Fin d2) (ZMod (p1 * Q)))
    (Z : Matrix (Fin d2) (Fin m) (ZMod (p1 * Q)))
    (E_Y : Matrix (Fin d1) (Fin m) (ZMod (p1 * Q))) :
    Matrix.map (crtEncY M_r Z E_Y) (ZMod.castHom (dvd_mul_left Q p1) (ZMod Q)) =
      Matrix.map E_Y (ZMod.castHom (dvd_mul_left Q p1) (ZMod Q)) := by
  sorry
