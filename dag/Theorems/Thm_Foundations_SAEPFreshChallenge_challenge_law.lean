import Definitions.Def_Foundations_SAEPFreshChallenge

namespace Foundations.SAEPFreshChallenge
open SigabaNeo Cslib ROM OAEPPlusROM


theorem challenge_law (w : Widths) (N e : ℕ) (m : Word) (hm : m.length=w.msg) :
    (SAEPPlusRSA.enc w N e m empty).map Prod.fst =
      (uniformWord (SAEPPlusRSA.width w)).map
        (fun x => SAEPPlusRSA.digits N.size ((SAEPPlusRSA.number x)^e%N)) := by
  sorry

end Foundations.SAEPFreshChallenge
