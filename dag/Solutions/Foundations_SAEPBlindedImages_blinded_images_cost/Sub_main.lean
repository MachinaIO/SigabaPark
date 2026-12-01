import Definitions.Def_Foundations_SAEPBlindedImages

namespace Foundations.SAEPBlindedImages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires MerkleBounds


theorem _root_.solution : ∃ K d : ℕ,∀ w E : ℕ,(driver w E).M.cost≤K*(w+E+1)^d := by
  exact uniform

end Foundations.SAEPBlindedImages
