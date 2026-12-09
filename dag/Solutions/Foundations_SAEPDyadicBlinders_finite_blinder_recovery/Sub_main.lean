import Definitions.Def_Foundations_SAEPDyadicBlinders

namespace Foundations.SAEPDyadicBlinders
open SigabaNeo Cslib ROM RSA SAEPInstanceTransfer SAEPBlindPredictor SAEPBlindAverage
open scoped ENNReal


theorem _root_.solution (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P : Predictor) (B : Machine)
    (realizes : ∀ pq∈primePairs rp.primeBits rp.e,∀ y,y<pq.1*pq.2 →
      B.run (rsaWord rp (pq.1*pq.2) y)=finiteRun rp b P (pq.1*pq.2) y) :
    (∑' pq,modLaw rp keys pq * prediction rp b P (pq.1*pq.2)^2) ≤
      256*mass B (rsaInstances rp)+128/(2:ℝ≥0∞)^(b/L) := by
  exact transfer rp keys b L hl large margin P B realizes

end Foundations.SAEPDyadicBlinders
