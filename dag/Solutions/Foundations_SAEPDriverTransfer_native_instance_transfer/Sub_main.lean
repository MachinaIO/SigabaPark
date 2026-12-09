import Definitions.Def_Foundations_SAEPDriverTransfer

namespace Foundations.SAEPDriverTransfer
open SigabaNeo Cslib ROM RSA SAEPInstanceTransfer SAEPInstancePredictor
open SAEPBlindedPredictions SAEPUnitDriverLaw
open scoped ENNReal


theorem _root_.solution (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P E : Machine) (decode : Decodes rp b E) :
    (∑' pq,modLaw rp keys pq * prediction rp b (predictor rp P) (pq.1*pq.2)^2) ≤
      1024*mass (machine rp P E) (rsaInstances rp)+128/(2:ℝ≥0∞)^(b/L) := by
  exact transfer rp keys b L hl large margin P E decode

end Foundations.SAEPDriverTransfer
