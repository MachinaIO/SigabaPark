import Definitions.Def_Foundations_SAEPTwoBlocks

namespace Foundations.SAEPTwoBlocks
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM SAEPPlusRSA SAEPAffineRecovery SAEPRecoverRSA


theorem _root_.solution {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : ℕ) (hx : x<p*q) :
    ((Probability.PMF.uniformOfFintype (ZMod (p*q))).toOuterMeasure (failure (p*q) k x)).toReal ≤
      ((2*bound (p*q) k-1:ℕ):ℝ)^2/(p*q:ℕ) := by
  exact failure_probability hp hq k bp bq unit x hx

end Foundations.SAEPTwoBlocks
