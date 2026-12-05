import Definitions.Def_Foundations_BlockTupleTape

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashComposeMachineView
open Foundations.BlockTupleTape

theorem solution (n L : ℕ) (hn : 0<n) (q : WordHashEncoder.Domain (CBCKeyedBlocks.lengths n L)) :
    (machine n L).run q.val=PMF.pure (encodeTuple (ANSIRawMachine.chunk n hn q.val)) := by
  exact Foundations.BlockTupleTape.law n L hn q
