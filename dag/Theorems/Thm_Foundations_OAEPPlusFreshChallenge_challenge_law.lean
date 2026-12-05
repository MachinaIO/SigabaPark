import Definitions.Def_Foundations_OAEPPlusFreshChallenge

namespace Foundations.OAEPPlusFreshChallenge
open SigabaNeo Cslib ROM OAEPPlusROM


theorem challenge_law (w : Widths) (m r : Word) (hm : m.length=w.msg) (hr : r.length=w.seed) :
    (OAEPPlusROM.pad w m r empty).map Prod.fst = uniformWord (w.msg+w.tag+w.seed) := by
  sorry

end Foundations.OAEPPlusFreshChallenge
