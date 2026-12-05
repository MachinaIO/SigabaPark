import Definitions.Def_Foundations_SAEPNaturalDescent

namespace Foundations.SAEPNaturalDescent
open SAEPEuclideanStep SAEPShortSolver


theorem unsigned_lift (n s c j : ℕ) (hs : 0<s) (hc : c<n) :
    lift n s c j = (ceilLift n s c j : ℤ) := by
  sorry

end Foundations.SAEPNaturalDescent
