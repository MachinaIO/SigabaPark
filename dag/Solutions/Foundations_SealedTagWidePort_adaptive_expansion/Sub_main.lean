import Definitions.Def_Foundations_SealedTagWidePort

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM
open Foundations.SealedTagWidePort

theorem solution (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) (g : W → W) (x : W) :
    (machine v d L m hl A).runWith (ParallelRuntimeVector.host g) x () =
      A.runWith (ParallelRuntimeVector.host (expanded v d L m hl g)) x () := by
  exact SealedTagWidePort.online v d L m hl A g x
