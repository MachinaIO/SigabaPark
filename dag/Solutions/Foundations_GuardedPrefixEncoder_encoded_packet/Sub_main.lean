import Definitions.Def_Foundations_GuardedPrefixEncoder

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open GuardedPrefixHistory (history bit)
open GuardedPrefixTape (W)
open Foundations.GuardedPrefixEncoder

theorem solution (B t C : ℕ) (E : Machine) (closed : Bool) (q e : W) (xs : List (W × W))
    (enc : E.run q=PMF.pure e) (a : q.length≤C) (b : e.length≤C) (c : (history xs).length≤C)
    (ht : xs.length≤t) (hw : ∀ z ∈ xs,z.1.length<B ∧ z.2.length<B) :
    (machine B t C E).run (encodeTuple [[closed],q,history xs]) =
      PMF.pure (if closed || bit q e xs then [] else encodeTuple [e,history ((q,e)::xs)]) := by
  exact Foundations.GuardedPrefixEncoder.law B t C E closed q e xs enc a b c ht hw
