import Definitions.Def_WE_ShortMinRank

open AdvancedEncryption.WE.ShortMinRank

theorem solution
    (p1 Q d1 d2 m : ℕ)
    (M_r : Matrix (Fin d1) (Fin d2) (ZMod (p1 * Q)))
    (Z : Matrix (Fin d2) (Fin m) (ZMod (p1 * Q)))
    (E_Y : Matrix (Fin d1) (Fin m) (ZMod (p1 * Q))) :
    Matrix.map (crtEncY M_r Z E_Y) (ZMod.castHom (dvd_mul_left Q p1) (ZMod Q)) =
      Matrix.map E_Y (ZMod.castHom (dvd_mul_left Q p1) (ZMod Q)) := by
  ext i j
  simp [crtEncY, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, map_natCast, ZMod.natCast_self]
