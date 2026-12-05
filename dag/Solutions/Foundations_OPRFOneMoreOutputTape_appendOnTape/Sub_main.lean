import Definitions.Def_Foundations_OPRFOneMoreOutputTape

open Foundations Foundations.OPRFOneMoreOutputTape
open SigabaNeo Cslib Turing ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (s : Cache Word G Y) (x : Word) (g : G) (y : Y)
    (n : ℕ) (idx : (unary (assign s (x,g)).1).length≤n) (hg : (C.group g).length≤n)
    (ho : (output C s).length≤n) :
    (machine n).run (encodeTuple [unary (assign s (x,g)).1,C.group g,output C s]) =
      PMF.pure (output C (putSecond s x g y)) := by
  exact Foundations.OPRFOneMoreOutputTape.fresh_output C s x g y n idx hg ho
