import Definitions.Def_Foundations_SAEPBlindUnits

namespace Foundations.SAEPBlindUnits
open Cslib Cslib.Probability SAEPBlindAverage SAEPAffineRecovery SAEPTwoBlocks
open scoped ENNReal


theorem _root_.solution {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (e k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : (ZMod (p*q))ˣ) (P : ZMod (p*q) → PMF ℕ) :
    score (units (p*q)) P 1 e k ^ 2 ≤
      experiment (units (p*q)) P ((x : ZMod (p*q))^e) e k (some (x : ZMod (p*q))) +
      (((2*bound (p*q) k-1)^2:ℕ):ℝ≥0∞)/(Fintype.card (ZMod (p*q))ˣ:ℝ≥0∞) := by
  exact recovery hp hq e k bp bq unit x P

end Foundations.SAEPBlindUnits
