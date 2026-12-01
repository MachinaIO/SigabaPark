import Definitions.Def_Foundations_SigmaBookCoinMark

namespace Foundations.SigmaBookCoinMark
open SigabaNeo Cslib IDNamedFork Turing

theorem _root_.solution {B h : ℕ} (A : Machine 1) (x pre oldCoins newCoins : W) (v v' : Fin B → C h)
    (j : Fin B) (t : W) (reached : (evaluate A x pre v).2[j.val]?=some t)
    (same : ∀ i<j,v i=v' i) :
    (evaluate A x (pre++oldCoins) v).2[j.val]?=some t ∧
    (evaluate A x (pre++newCoins) v').2[j.val]?=some t := by
  apply stable <;> assumption

end Foundations.SigmaBookCoinMark
