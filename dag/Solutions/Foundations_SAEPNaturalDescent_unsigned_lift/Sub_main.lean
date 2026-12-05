import Definitions.Def_Foundations_SAEPNaturalDescent

namespace Foundations.SAEPNaturalDescent
open SAEPEuclideanStep SAEPShortSolver


theorem _root_.solution (n s c j : ℕ) (hs : 0<s) (hc : c<n) :
    lift n s c j = (ceilLift n s c j : ℤ) := by
  exact lift_law n s c j hs hc

end Foundations.SAEPNaturalDescent
