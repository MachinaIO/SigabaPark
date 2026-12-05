import Definitions.Def_Foundations_HybridROMCache

namespace Foundations.HybridROMCache
open SigabaNeo ROM Cascade.CacheLookup Cascade.RedLookup GGMHM


theorem lookup_uniform : ∃ K : ℕ, ∀ (h : ROM.Params) (Q : ℕ),
    (lookup h Q).cost ≤ K*((h.maxInput+h.outLen+Q+1)^4) := by
  sorry

end Foundations.HybridROMCache
