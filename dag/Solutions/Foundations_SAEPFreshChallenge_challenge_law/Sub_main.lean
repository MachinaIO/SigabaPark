import Definitions.Def_Foundations_SAEPFreshChallenge

namespace Foundations.SAEPFreshChallenge
open SigabaNeo Cslib ROM OAEPPlusROM


theorem _root_.solution (w : Widths) (N e : ℕ) (m : Word) (hm : m.length=w.msg) :
    (SAEPPlusRSA.enc w N e m empty).map Prod.fst =
      (uniformWord (SAEPPlusRSA.width w)).map
        (fun x => SAEPPlusRSA.digits N.size ((SAEPPlusRSA.number x)^e%N)) := by
  exact ciphertext w N e m hm

end Foundations.SAEPFreshChallenge
