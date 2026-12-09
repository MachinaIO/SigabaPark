import Definitions.Def_Foundations_ParallelLiveRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Turing ElGamalM EtMR MRoutine
open ParallelLivePacket (W)
open Foundations.ParallelLiveRelay

theorem solution (M : Machine) (t H : ℕ) (A : Machine 1) (x : W) :
    let T := (Fetch.fetch A).time
    (machine M t H A x).cost≤(InlineFwd.fwdFactor0 (ports M t T H x) (clock M t T H x) (H+x.length) 0*
      InlineFwd.wsFactor 0)*(111*A.cost) := by
  exact Foundations.ParallelLiveRelay.cost M t H A x
