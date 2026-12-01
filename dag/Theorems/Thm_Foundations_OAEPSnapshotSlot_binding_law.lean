import Definitions.Def_Foundations_OAEPSnapshotSlot

namespace Foundations.OAEPSnapshotSlot
open Cslib SigabaNeo GGM GGMHM ROM ROMKDF CacheEncoding Cascade.RedLookup


theorem binding_law (h : ROM.Params) (A : Machine 1) (j : ℕ) (x : Word) :
    (machine h A j).run x = (A.runWith (fun q => ROM.hash h true q.2) x empty).map
      (fun z => (rows z.2).getD j []) := by
  sorry

end Foundations.OAEPSnapshotSlot
