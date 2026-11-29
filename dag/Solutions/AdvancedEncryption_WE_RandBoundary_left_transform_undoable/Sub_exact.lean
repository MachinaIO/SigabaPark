import Definitions.Def_WE_RandBoundary

open AdvancedEncryption.WE.RandBoundary

theorem solution
    {q N m n : ℕ}
    (L Linv : Matrix (Fin N) (Fin N) (ZMod q))
    (H Hrand : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) (ZMod q))
    (h : isLeftTransform L Linv H Hrand) :
    Linv * lweSample Hrand Z E = lweSample H Z (Linv * E) := by
  rcases h with ⟨hinv, hH⟩
  unfold lweSample
  rw [hH, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
