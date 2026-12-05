import Definitions.Def_Foundations_OAEPEagerPublicGame

namespace Foundations.OAEPEagerPublicGame
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPPlusROM OAEPTDFPublicSearch


theorem exposed_equivalence (w : Widths) (D : Trapdoor) (pk sk : Word) (hc : TDF.Correct D.t D.impl)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : TDF.samp D.t D.impl pk=uniformWord (w.msg+w.tag+w.seed))
    (raw : Word → Word) (size : ∀ k,(raw k).length=(params w).outLen)
    (b : Bool) (A : Machine 3) (x : Word) :
    plusGame false w D pk sk raw b A x=plusGame true w D pk sk raw b A x := by
  sorry

end Foundations.OAEPEagerPublicGame
