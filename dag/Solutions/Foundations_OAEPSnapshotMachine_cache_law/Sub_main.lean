import Definitions.Def_Foundations_OAEPSnapshotMachine

namespace Foundations.OAEPSnapshotMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib Turing ROM ROMKDF
open GGMRoutine CacheEncoding OAEPSnapshotHost
open ROMKDF.Recorder (node)


theorem _root_.solution (h : ROM.Params) (A : Machine 1) (x : Word) :
    (machine h A).run x = (A.runWith (fun q => ROM.hash h true q.2) x empty).map (fun z => cache z.2) := by
  exact law h A x

end Foundations.OAEPSnapshotMachine
