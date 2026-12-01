import Definitions.Def_Foundations_OAEPImageSampler

namespace Foundations.OAEPImageSampler
open SigabaNeo SigabaNeo.Tape Cslib ROM OAEPGuardedGame


theorem _root_.solution (w : OAEPPlusROM.Widths) (D : Trapdoor) (pk sk m : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : TDF.samp D.t D.impl pk=uniformWord (w.msg+w.tag+w.seed)) (hm : m.length=w.msg) :
    (machine D).run (packet pk)=(uniformWord w.seed).bind fun r =>
      (OAEPPlusROM.pad w m r empty).bind fun z => TDF.eval D.t D.impl pk z.1 := by
  exact plus w D pk sk m hk domain hm

end Foundations.OAEPImageSampler
