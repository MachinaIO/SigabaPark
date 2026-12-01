import Definitions.Def_Foundations_OAEPEagerPublicGame

namespace Foundations.OAEPEagerPublicGame
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPPlusROM OAEPTDFPublicSearch


theorem _root_.solution (f : Format) (D : Trapdoor) (pk sk : Word) (hc : TDF.Correct D.t D.impl)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (domain : uniformDomain f D)
    (raw : Word → Word) (b : Bool) (A : Machine 3) (x : Word) :
    guardedGame false f D pk sk raw b A x=guardedGame true f D pk sk raw b A x := by
  exact guarded_game f D pk sk hc hk domain raw b A x

end Foundations.OAEPEagerPublicGame
