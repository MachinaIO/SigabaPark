import Definitions.Def_Foundations_OAEPSnapshotSlot

namespace Foundations.OAEPSnapshotSlot
open Cslib SigabaNeo GGM GGMHM ROM ROMKDF CacheEncoding Cascade.RedLookup


theorem _root_.solution : ∃ K d : ℕ, ∀ (h : ROM.Params) (A : Machine 1) (j : ℕ), j≤A.time →
    (machine h A j).cost ≤ K*(1+h.maxInput+h.outLen+A.cost)^d := by
  exact uniform

end Foundations.OAEPSnapshotSlot
