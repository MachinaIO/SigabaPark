import Definitions.Def_Foundations_ParallelLiveOffset

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ModArith
open ParallelOffsetMachine (W core post port)
open Foundations.ParallelLiveOffset

theorem Foundations.ParallelLiveOffset.runtime_multiplier (w p : ℕ) (i x k : W) (hi : i.length=w) (hx : x.length=w) (hw : 0<w)
    (room : 2*p≤2^w) (bound : p<2^w) (pos : val i<p) (msg : val x<p) :
    code w p (i++x++k)=toBits w ((val x+val i*val k)%p) := by
  sorry
