import Definitions.Def_Foundations_RSARevealAccepted

open Foundations Foundations.RSARevealAccepted SigabaNeo

theorem solution (A : Machine 1) (w e n y : ℕ) (zs : List ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^w) (hy : y<n) (len : zs.length=ms.length) (hz : ∀ z∈zs,z<n) :
    let r:=replies w zs ms
    let pub:=encodeTuple ((flags ms).map (image w e n y zs))
    (machine A w e ms).run (encodeTuple (inputs w n y zs))=
      (A.runWith (fun q (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 r,())) pub ()).map
        (fun z => SigabaNeo.Inline.pairOut z.1 (RSARevealRuntime.state pub r)) := by
  exact Foundations.RSARevealAccepted.execution A w e n y zs ms hn hw hy len hz
