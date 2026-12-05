import Definitions.Def_Foundations_ParallelOffsetCompiler

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open SigabaNeo.Lattices.Algo
open ParallelOffsetMachine (W machine setup core post)
open ParallelOffsetRelay (word)
open Foundations.ParallelOffsetCompiler

theorem solution {p L : ℕ} [NeZero p] (w : ℕ) (hw : 0<w) (room : 2*p≤2^w) (idx : Fin L ↪ ZMod p)
    (k : ZMod p) (x : Fin L × ZMod p) :
    code w p k.val (word w (idx x.1)++word w x.2)=word w (ParallelMaskPrime.offset idx k x) := by
  exact Foundations.ParallelOffsetCompiler.canonical w hw room idx k x
