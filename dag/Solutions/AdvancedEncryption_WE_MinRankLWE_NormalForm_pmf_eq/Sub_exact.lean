import Definitions.Def_WE_MinRankLWE_NormalForm

open AdvancedEncryption.WE.MinRankLWE.NormalForm Cslib.Probability

theorem solution
    {q d1 L n : ℕ} [NeZero q]
    (C : Matrix (Fin L) (Fin d1) (ZMod q))
    (errLaw : PMF (Matrix (Fin d1) (Fin n) (ZMod q) × Matrix (Fin L) (Fin n) (ZMod q))) :
    rawCipherLaw C errLaw = normalFormLaw C errLaw := by
  unfold rawCipherLaw normalFormLaw
  rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))) errLaw]
  conv_rhs =>
    rw [_root_.PMF.bind_comm (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))) errLaw]
  congr 1
  funext E
  have hu := Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight E.1)
  have h1 :
      (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).bind
        (fun Z => _root_.PMF.pure (Z + E.1, C * Z + E.2)) =
      (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).map
        (fun Z => (Z + E.1, C * Z + E.2)) := rfl
  have h2 :
      (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).bind
        (fun X => _root_.PMF.pure (X, C * X - C * E.1 + E.2)) =
      (PMF.uniformOfFintype (Matrix (Fin d1) (Fin n) (ZMod q))).map
        (fun X => (X, C * X - C * E.1 + E.2)) := rfl
  rw [h1, h2]
  conv_rhs => rw [← hu, _root_.PMF.map_comp]
  congr 1
  funext Z
  apply Prod.ext
  · rfl
  · simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [Matrix.mul_add, add_sub_cancel_right]
