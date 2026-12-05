import Definitions.Def_Foundations_ParallelOffsetMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ModArith Cslib Turing
open Foundations.ParallelOffsetMachine

theorem Foundations.ParallelOffsetMachine.native_evaluation (w p k : ℕ) (i x : W) (hi : i.length=w) (hx : x.length=w) (hw : 0<w)
    (room : 2*p≤2^w) (bound : p<2^w) (key : k<p) (pos : val i<p) (msg : val x<p) :
    (machine w p k).run (i++x)=PMF.pure (toBits w ((val x+val i*k)%p)) := by
  sorry
