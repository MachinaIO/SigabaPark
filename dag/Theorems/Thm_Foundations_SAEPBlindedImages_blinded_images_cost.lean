import Definitions.Def_Foundations_SAEPBlindedImages

namespace Foundations.SAEPBlindedImages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires MerkleBounds


theorem blinded_images_cost : ∃ K d : ℕ,∀ w E : ℕ,(driver w E).M.cost≤K*(w+E+1)^d := by
  sorry

end Foundations.SAEPBlindedImages
