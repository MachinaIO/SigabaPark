import Definitions.Def_Foundations_SAEPUnsignedDecoder

namespace Foundations.SAEPUnsignedDecoder
open SAEPEuclideanStep SAEPShortSolver SAEPNaturalDescent SAEPFrameStack


theorem unsigned_stack_recovery (n a b B : ℕ) (hn : 0<n) :
    (decoder n a b B).map Int.ofNat=SAEPShortSolver.recover n a b B := by
  sorry

end Foundations.SAEPUnsignedDecoder
