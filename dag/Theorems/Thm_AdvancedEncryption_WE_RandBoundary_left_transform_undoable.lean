import Definitions.Def_WE_RandBoundary

open AdvancedEncryption.WE.RandBoundary

theorem AdvancedEncryption.WE.RandBoundary.left_transform_undoable
    {q N m n : ℕ}
    (L Linv : Matrix (Fin N) (Fin N) (ZMod q))
    (H Hrand : Matrix (Fin N) (Fin m) (ZMod q))
    (Z : Matrix (Fin m) (Fin n) (ZMod q))
    (E : Matrix (Fin N) (Fin n) (ZMod q))
    (h : isLeftTransform L Linv H Hrand) :
    Linv * lweSample Hrand Z E = lweSample H Z (Linv * E) := by sorry
