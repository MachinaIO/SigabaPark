import Definitions.Def_Foundations_GuardedPrefixMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open GuardedPrefixHistory (history bit scan flags)
open GuardedPrefixTape (W)
open Foundations.GuardedPrefixMachine

theorem solution (B t C : ℕ) (q e : W) (xs : List (W × W)) (hq : q.length≤C) (he : e.length≤C)
    (hh : (history xs).length≤C) (ht : xs.length≤t) (hw : ∀ z ∈ xs,z.1.length<B ∧ z.2.length<B) :
    (machine B t C).run (encodeTuple [q,e,history xs])=PMF.pure [bit q e xs] := by
  exact Foundations.GuardedPrefixMachine.law B t C q e xs hq he hh ht hw
