import Definitions.Def_Foundations_SAEPCacheLowBlock
namespace Foundations.SAEPCacheLowBlock
open SigabaNeo Cslib ROM RSA SAEPPlusRSA OAEPCacheAddress SAEPBlindedPredictions
open SAEPInstancePredictor
open scoped ENNReal
theorem _root_.solution : ∃ C d : ℕ,∀ (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (p : ROM.Params) (b k : ℕ) (A : Machine 1),∃ B : Machine,
    B.cost≤C*(1+p.maxInput+p.outLen+A.cost+k)^d ∧
    (transcript rp keys p b A).toOuterMeasure {z | ∃ addr∈z.2,addr.drop k=z.1} ≤
      A.time*(2*((∑' pq,modLaw rp keys pq * SAEPInstanceTransfer.prediction rp b
        (SAEPDriverTransfer.predictor rp B) (pq.1*pq.2))+2/(2:ℝ≥0∞)^(rp.primeBits-1))) := by
  exact SAEPCacheLowBlock.uniform
end Foundations.SAEPCacheLowBlock
