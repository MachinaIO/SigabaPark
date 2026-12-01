import Definitions.Def_Foundations_SAEPUnsignedDecoder

namespace Foundations.SAEPUnsignedDecoder
open SAEPEuclideanStep SAEPShortSolver SAEPNaturalDescent SAEPFrameStack


theorem _root_.solution (n a b B : ℕ) (hn : 0<n) :
    (decoder n a b B).map Int.ofNat=SAEPShortSolver.recover n a b B := by
  exact decode_law n a b B hn

end Foundations.SAEPUnsignedDecoder
