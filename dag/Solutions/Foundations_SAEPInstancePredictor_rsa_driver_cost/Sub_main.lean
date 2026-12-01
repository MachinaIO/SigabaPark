import Definitions.Def_Foundations_SAEPInstancePredictor

namespace Foundations.SAEPInstancePredictor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open RSAHashStages RSAHashWires ShamirRoot SAEPBlindedPredictions MerkleBounds
open scoped ENNReal


theorem _root_.solution : ∃ K d : ℕ,∀ rp : RSA.Params,∀ P : Machine,
    (driver rp P).cost≤K*(rp.primeBits+rp.e.size+P.cost+1)^d := by
  exact uniform

end Foundations.SAEPInstancePredictor
