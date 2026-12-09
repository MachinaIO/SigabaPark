import Definitions.Def_Foundations_SAEPBlindedPredictions

namespace Foundations.SAEPBlindedPredictions
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open GGMHM GlueP ShamirRoot RSAHashStages RSAHashWires MerkleBounds SAEPBlindedImages


theorem _root_.solution : ∃ K d : ℕ,∀ w E : ℕ,∀ P : Machine,(machine w E P).cost≤K*(w+E+P.cost+1)^d := by
  exact uniform

end Foundations.SAEPBlindedPredictions
