import Definitions.Def_Foundations_SAEPBlindUnits

namespace Foundations.SAEPBlindUnits
open Cslib Cslib.Probability SAEPBlindAverage SAEPAffineRecovery SAEPTwoBlocks
open scoped ENNReal
variable {N : ℕ} [NeZero N]

theorem _root_.solution (k : ℕ) : penalty (units N) k ≤
    (((2*bound N k-1)^2:ℕ):ℝ≥0∞)/(Fintype.card (ZMod N)ˣ:ℝ≥0∞) := by
  exact penalty_le k

end Foundations.SAEPBlindUnits
