import Definitions.Def_Foundations_OAEPExposedDecryption

namespace Foundations.OAEPExposedDecryption
open ROM OAEPPlusROM OAEPChecksumSearch


theorem public_decryption (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (log : List Word) (y : Word) :
    search sa w G H T F log y=checked sa w G H T F I log y := by
  sorry

end Foundations.OAEPExposedDecryption
