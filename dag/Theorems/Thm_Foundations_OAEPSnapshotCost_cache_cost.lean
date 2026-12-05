import Definitions.Def_Foundations_OAEPSnapshotCost

namespace Foundations.OAEPSnapshotCost
open SigabaNeo SigabaNeo.Inline ROM MerkleBounds ROMKDF CacheEncoding OAEPSnapshotHost OAEPSnapshotMachine
open ROMKDF.Recorder (node)


theorem cache_cost : ∃ C e : ℕ, ∀ (h : ROM.Params) (A : Machine 1),
    (machine h A).cost ≤
      C*(1+h.maxInput+h.outLen+A.cost)^e := by
  sorry

end Foundations.OAEPSnapshotCost
