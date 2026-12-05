import Definitions.Def_Foundations_SAEPUnitDriverLaw

namespace Foundations.SAEPUnitDriverLaw
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSA SAEPInstancePredictor
open SAEPBlindedPredictions
open scoped ENNReal


theorem _root_.solution (rp : RSA.Params) (P : Machine) (p q y : ℕ) (key : (p,q)∈primePairs rp.primeBits rp.e)
    (hy : y<p*q) (out : Word) :
    ideal rp P (p*q) y out≤256*(SAEPInstancePredictor.driver rp P).run (rsaWord rp (p*q) y) out := by
  exact compare rp P p q y key hy out

end Foundations.SAEPUnitDriverLaw
