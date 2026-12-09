import Definitions.Def_Foundations_OAEPFreshChallenge

namespace Foundations.OAEPFreshChallenge
open SigabaNeo Cslib ROM OAEPMaskingROM


theorem _root_.solution (f : OAEPGuardedGame.Format) (T : OAEPGuardedGame.Trapdoor) (pk m : Word)
    (valid : OAEPData.valid f.z f.digest m) :
    (OAEPGuardedGame.encrypt f T pk m empty).map Prod.fst =
      (uniformWord (f.h+f.z)).bind fun bits =>
        TDF.eval T.t T.impl pk (List.replicate 8 false ++ bits) := by
  exact ciphertext f T pk m valid

end Foundations.OAEPFreshChallenge
