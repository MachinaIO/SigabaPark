import Definitions.Def_WE_NPAtlas

open AdvancedEncryption.WE.NPAtlas

theorem AdvancedEncryption.WE.NPAtlas.gap3lin_syndrome_cancel
    {q k N n : ℕ}
    (HA : Matrix (Fin k) (Fin N) (ZMod q))
    (A : Matrix (Fin N) (Fin n) (ZMod q))
    (α : ZMod q)
    (x s : Fin n → ZMod q)
    (eYes eEnc : Fin N → ZMod q)
    (hHA : isParityCheck HA A) :
    HA.mulVec (gap3linCipher α (A.mulVec x + eYes) A s eEnc) =
      α • HA.mulVec eYes + HA.mulVec eEnc := by sorry
