import Definitions.Def_Foundations_OAEPSnapshotSlot

namespace Foundations.OAEPSnapshotSlot
open Cslib SigabaNeo GGM GGMHM ROM ROMKDF CacheEncoding Cascade.RedLookup


theorem _root_.solution (h : ROM.Params) (A : Machine 1) (j : ℕ) (x : Word) :
    (machine h A j).run x = (A.runWith (fun q => ROM.hash h true q.2) x empty).map
      (fun z => (rows z.2).getD j []) := by
  exact law h A j x

end Foundations.OAEPSnapshotSlot
