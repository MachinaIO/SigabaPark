import Definitions.Def_Foundations_SAEPAffineRecovery

namespace Foundations.SAEPAffineRecovery
open Cslib
variable (N : ℕ) [NeZero N]

theorem _root_.solution (B : ℕ) :
    ((Probability.PMF.uniformOfFintype (ZMod N)).toOuterMeasure
      (exceptional N B : Set (ZMod N))).toReal ≤ ((2*B-1 : ℕ):ℝ)^2/N := by
  exact probability N B

end Foundations.SAEPAffineRecovery
