import Definitions.Def_Foundations_SAEPBlindAverage

namespace Foundations.SAEPBlindAverage
open SAEPBlindPredictor SAEPTwoBlocks SAEPRecoverRSA SAEPAffineRecovery
open scoped ENNReal


theorem _root_.solution {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (e k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : ZMod (p*q)) (μ : PMF (ZMod (p*q))ˣ)
    (P : ZMod (p*q) → PMF ℕ) :
    score μ P x e k ^ 2 ≤ experiment μ P (x^e) e k (some x) + penalty μ k := by
  exact squared hp hq e k bp bq unit x μ P

end Foundations.SAEPBlindAverage
