import Definitions.Def_Foundations_SAEPGeneratedRecovery

namespace Foundations.SAEPGeneratedRecovery
open Cslib RSA SAEPTwoBlocks SAEPBlindAverage
open scoped ENNReal


theorem _root_.solution (rp : Params) (p q b L : ℕ) [NeZero (p*q)]
    (key : (p,q)∈primePairs rp.primeBits rp.e) (hl : 0<L)
    (large : 4*L≤b) (margin : (2*L+1)*b≤L*(p*q).size)
    (x : (ZMod (p*q))ˣ) (P : ZMod (p*q) → PMF ℕ) :
    let k := (p*q).size-1-b
    score (SAEPBlindUnits.units (p*q)) P 1 rp.e k ^ 2 ≤
      experiment (SAEPBlindUnits.units (p*q)) P ((x : ZMod (p*q))^rp.e) rp.e k (some (x : ZMod (p*q))) +
      128/(2:ℝ≥0∞)^(b/L) := by
  exact recovery rp p q b L key hl large margin x P

end Foundations.SAEPGeneratedRecovery
