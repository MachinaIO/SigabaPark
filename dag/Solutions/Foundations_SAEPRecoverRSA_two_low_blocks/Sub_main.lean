import Definitions.Def_Foundations_SAEPRecoverRSA

namespace Foundations.SAEPRecoverRSA
open SAEPShortSolver SAEPAffineRecovery


theorem _root_.solution {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (B k : ℕ) (bp : B≤p) (bq : B≤q) (a : ZMod (p*q))
    (good : a∉exceptional (p*q) B) (powUnit : IsUnit ((2 : ZMod (p*q))^k))
    (r s : ℕ) (u v : Fin B)
    (relation : (s:ZMod (p*q))+2^k*v.val=a*((r:ZMod (p*q))+2^k*u.val)) :
    decode (p*q) B k a r s = some ((r:ℤ)+2^k*u.val) := by
  exact rsa_recovery hp hq B k bp bq a good powUnit r s u v relation

end Foundations.SAEPRecoverRSA
