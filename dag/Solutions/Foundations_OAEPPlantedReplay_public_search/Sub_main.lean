import Definitions.Def_Foundations_OAEPPlantedReplay

namespace Foundations.OAEPPlantedReplay
open ROM OAEPPlusROM OAEPChecksumSearch


theorem _root_.solution (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (issued : Issued) (ok : ∀ rm∈issued,rm.1.length=w.seed ∧ rm.2.length=w.msg)
    (log : List Word) (y : Word) (fresh : y∉images sa G H T F issued) :
    OAEPExposedDecryption.checked sa w G H T F I (checks sa issued++log) y =
      search sa w G H T F log y := by
  exact exposed sa w G H T F I ht inv issued ok log y fresh

end Foundations.OAEPPlantedReplay
