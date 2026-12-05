import Definitions.Def_Foundations_SAEPLowBlockLaw

namespace Foundations.SAEPLowBlockLaw
open SigabaNeo Cslib RSA RSAHashBridge RSATDF SAEPPlusRSA
open scoped ENNReal

theorem padded_to_unit_prediction (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b : ℕ) (P : SAEPInstanceTransfer.Predictor) :
    let D := modLaw rp keys
    let chance := fun n : ℕ => ∑' w,uniformWord (n.size-1) w *
      P n ((number w : ZMod n)^rp.e) (number w%2^(n.size-1-b))
    (∑' pq,D pq * chance (pq.1*pq.2)) ≤ 2*((∑' pq,D pq *
      SAEPInstanceTransfer.prediction rp b P (pq.1*pq.2))+2/(2:ℝ≥0∞)^(rp.primeBits-1)) := by
  sorry
end Foundations.SAEPLowBlockLaw
