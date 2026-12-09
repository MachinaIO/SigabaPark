import Definitions.Def_Foundations_SAEPEuclideanClock

namespace Foundations.SAEPEuclideanClock
open SAEPEuclideanStep SAEPShortSolver


theorem fixed_rounds (n a b B : ℕ) : decoder n a b B=SAEPShortSolver.recover n a b B := by
  sorry

end Foundations.SAEPEuclideanClock
