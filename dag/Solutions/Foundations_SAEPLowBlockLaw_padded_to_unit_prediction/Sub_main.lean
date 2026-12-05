import Definitions.Def_Foundations_SAEPLowBlockLaw

namespace Foundations.SAEPLowBlockLaw
open SigabaNeo Cslib RSA RSAHashBridge RSATDF SAEPPlusRSA
open scoped ENNReal

theorem _root_.solution (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b : ℕ) (P : SAEPInstanceTransfer.Predictor) :
    let D := modLaw rp keys
    let chance := fun n : ℕ => ∑' w,uniformWord (n.size-1) w *
      P n ((number w : ZMod n)^rp.e) (number w%2^(n.size-1-b))
    (∑' pq,D pq * chance (pq.1*pq.2)) ≤ 2*((∑' pq,D pq *
      SAEPInstanceTransfer.prediction rp b P (pq.1*pq.2))+2/(2:ℝ≥0∞)^(rp.primeBits-1)) := by
  exact SAEPLowBlockLaw.generated rp keys b P
end Foundations.SAEPLowBlockLaw
