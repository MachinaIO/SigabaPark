import Definitions.Def_Foundations_SAEPEuclideanClock

namespace Foundations.SAEPEuclideanClock
open SAEPEuclideanStep SAEPShortSolver


theorem _root_.solution (n a b B : ℕ) : decoder n a b B=SAEPShortSolver.recover n a b B := by
  exact law n a b B

end Foundations.SAEPEuclideanClock
