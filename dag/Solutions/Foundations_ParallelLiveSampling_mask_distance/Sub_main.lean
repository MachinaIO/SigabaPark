import Definitions.Def_Foundations_ParallelLiveSampling

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open SigabaNeo.Lattices.Algo (val)
open ParallelRuntimeVector (host)
open Foundations.ParallelLiveSampling

theorem solution {p L n : ℕ} [Fact p.Prime] (w t : ℕ) (hw : 0<w) (hn : 0<n) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (E : Machine) (A : Machine 1) (f : Block w → Block n) (g : Block n → Block n)
    (outer : ∀ z,E.run (PRF.funWord z)=PMF.pure (PRF.funWord (g z))) (x input : W)
    (admitted : queries (allowed w A.time idx) (A.machine.runOracle A.time x)) :
    let F := fun y => PRF.funWord (f (PRF.wordFun w y))
    let real := ((ParallelLiveTag.machine w p t n L E A x).runWith (host F) input ()).map
      (fun z => MAC.Accepts z.1)
    let ideal := (Probability.PMF.uniformOfFintype (ZMod p)).bind fun k =>
      (A.runWith (ParallelInnerTag.oracle w p k.val n L A.time E F) x ()).map fun z => MAC.Accepts z.1
    |prob real (·=true)-prob ideal (·=true)|≤(p:ℝ)/2^t := by
  exact Foundations.ParallelLiveSampling.distance w t hw hn room idx E A f g outer x input admitted
