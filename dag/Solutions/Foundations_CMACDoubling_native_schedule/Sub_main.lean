import Definitions.Def_Foundations_CMACDoubling

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
open Foundations.CMACDoubling

theorem solution (G : Machine) (r x job : W) (hn : x≠[]) (call : G.run job=PMF.pure (encodeTuple [x])) :
    (machine G r x.length).run job = PMF.pure (encodeTuple [keys r x true,keys r x false]) := by
  exact Foundations.CMACDoubling.schedule G r x job hn call
