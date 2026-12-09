import Definitions.Def_Foundations_SAEPMargin

namespace Foundations.SAEPMargin
open SigabaNeo Cslib SAEPTwoBlocks


theorem _root_.solution {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (b L : ℕ) (hL : 0<L) (fits : b+1≤(p*q).size) (margin : (2*L+1)*b≤L*(p*q).size)
    (bp : bound (p*q) ((p*q).size-1-b)≤p) (bq : bound (p*q) ((p*q).size-1-b)≤q)
    (unit : IsUnit ((2:ZMod (p*q))^((p*q).size-1-b))) (x : ℕ) (hx : x<p*q) :
    ((Probability.PMF.uniformOfFintype (ZMod (p*q))).toOuterMeasure
      (failure (p*q) ((p*q).size-1-b) x)).toReal ≤ 32/(2:ℝ)^(b/L) := by
  exact probability hp hq b L hL fits margin bp bq unit x hx

end Foundations.SAEPMargin
