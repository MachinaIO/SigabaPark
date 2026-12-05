import Definitions.Def_Foundations_GuardedPrefixTransition

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open GuardedPrefixHistory (history words bit)
open GuardedPrefixTape (W)
open Foundations.GuardedPrefixTransition

theorem solution (C : ℕ) (closed : Bool) (q e : W) (xs : List (W × W))
    (a : q.length≤C) (b : e.length≤C) (c : (history xs).length≤C) :
    (machine C).cost≤KM*(10*C+12+5*(8*(C+2)+2)+(route C).pcount+2)^2 ∧
    (machine C).run (encodeTuple [[closed],[bit q e xs],q,e,history xs])=
      PMF.pure (if closed || bit q e xs then [] else encodeTuple [e,history ((q,e)::xs)]) := by
  exact Foundations.GuardedPrefixTransition.law C closed q e xs a b c
