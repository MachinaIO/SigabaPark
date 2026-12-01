import Definitions.Def_Foundations_RSARevealSamplePost

open Foundations Foundations.RSARevealSamplePost SigabaNeo SigabaNeo.Lattices.Algo

theorem solution (post : Machine) (w e b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    (sample post w e b T ms).run (RSABlinderTrial.input w n y)=
    (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w e b T) (ms.map (RSARevealTableMachine.argWord w n y))).bind
      (fun rs => if []∈rs then PMF.pure [] else post.run (encodeTuple (toBits w n::toBits w y::rs))) := by
  exact Foundations.RSARevealSamplePost.sampling post w e b T n y ms hn hw hy hb
