import Definitions.Def_Foundations_OAEPEagerPublicGame

namespace Foundations.OAEPEagerPublicGame
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPPlusROM OAEPTDFPublicSearch


theorem exposed_equivalence_guarded (f : Format) (D : Trapdoor) (pk sk : Word) (hc : TDF.Correct D.t D.impl)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (domain : uniformDomain f D)
    (raw : Word → Word) (b : Bool) (A : Machine 3) (x : Word) :
    guardedGame false f D pk sk raw b A x=guardedGame true f D pk sk raw b A x := by
  sorry

end Foundations.OAEPEagerPublicGame
