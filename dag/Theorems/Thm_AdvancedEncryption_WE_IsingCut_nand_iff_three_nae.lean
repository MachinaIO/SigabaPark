import Definitions.Def_WE_IsingCut

open AdvancedEncryption.WE.IsingCut

theorem AdvancedEncryption.WE.IsingCut.nand_iff_three_nae (x y z f : Bool) :
    triCutBool x z f + triCutBool y z f + triCutBool x y z ≤ 6 ∧
    (triCutBool x z f + triCutBool y z f + triCutBool x y z = 6 ↔
      (z != f) = !((x != f) && (y != f))) := by sorry
