import Definitions.Def_Foundations_OAEPImageSampler

namespace Foundations.OAEPImageSampler
open SigabaNeo SigabaNeo.Tape Cslib ROM OAEPGuardedGame


theorem _root_.solution (f : Format) (D : Trapdoor) (pk sk m : Word) (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : uniformDomain f D) (valid : OAEPData.valid f.z f.digest m) :
    (machine D).run (packet pk)=(encrypt f D pk m empty).map Prod.fst := by
  exact guarded f D pk sk m hk domain valid

end Foundations.OAEPImageSampler
